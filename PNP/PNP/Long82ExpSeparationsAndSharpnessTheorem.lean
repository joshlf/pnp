/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Long82CollapseAndCompletenessCore

/-!
# Long (1982) Strong Nondeterministic Truth-Table Transitivity, Exponential Separations & Sharpness

This module completes Timothy J. Long's (1982) structural theory of strong nondeterministic
polynomial-time reducibilities (`doi:10.1016/0304-3975(82)90085-8`):

1. **Unconditional `≤_{tt}^{SN}` transitivity & complete lattice (`long82_sn_transitivity_and_lattice`)**:
   composing two strong nondeterministic truth-table reductions by lockstep witness checking,
   query-list flattening, and answer-bit slicing.
2. **Unconditional strict separations in `EEXP = DTIME(2^{2^{O(n)}})` (recursive sets)**:
   - `long82_EEXP_sn_manyOne_strict_lt_1tt`: nontrivial infinite/co-infinite `bDiag ∈ InEEXP` with
     `bDiag^c ≤_{1-tt}^p bDiag` and `¬ (bDiag^c ≤_m^{SN} bDiag)`.
   - `long82_EEXP_sn_const_tt_strict_lt_sn_turing`: for every `k ≥ 1`, nontrivial
     `langA_k k, langB_k k ∈ InEEXP` with `langA_k k ≤_{(k+1)-tt}^p langB_k k` and
     `¬ (langA_k k ≤_{k-tt}^{SN} langB_k k)`.
3. **Exact `E = DTIME(2^{O(n)})` separation barrier & unconditional `E` separations**:
   - `e_nontrivial_sn_sep_iff_e_not_subset_np_inter_conp`: nontrivial `≤_m^{SN}` separation on `E`
     holds iff `E ⊄ NP ∩ co-NP`.
   - Unconditional `InE` separation with `emptyOracle`, unconditional nontrivial deterministic
     `≤_m^p ⊊ ≤_{1-tt}^p` on `E`, and conditional `P = NP →` nontrivial `≤_m^{SN} ⊊ ≤_{1-tt}^p` on `E`.
4. **Sharpness theorems & kernel-checked `decide` witnesses**:
   - `np_oracle_transitivity_iff_np_eq_conp`: plain `NP`-oracle transitivity holds iff `NP = co-NP`.
   - `inconsistent_mv_reducer_trivializes`: dropping `SN` consistency trivializes reducibility.
   - Three finite-domain kernel-checked `decide` witnesses.
-/

namespace PNP.Long82ExpSeparationsAndSharpnessTheorem

open PNP.Long82SNReducibilityCore
open PNP.Long82CollapseAndCompletenessCore

/-! ## Section 1: Strong Nondeterministic Truth-Table Transitivity (`≤_{tt}^{SN}`) -/

private theorem evalProg_isPair_of {f₁ s : Nat} {e : OracleProg} {B : Oracle} {env : List Word}
    {v : Word} (he : evalProg f₁ e B env = some (v, s)) :
    ∃ s', s' ≤ 3 * f₁ + 7 * v.length + 16 ∧
      evalProg (3 * f₁ + 7 * v.length + 16) (isPairProg e) B env =
        some ([pairWord (fstWord v) (sndWord v) == v], s') := by
  have hf := fstWord_length_le v; have hs := sndWord_length_le v
  have h1 := evalProg_unary_of (op := .fstW) (f := f₁ + 1) he (le_refl _)
  have h2 := evalProg_unary_of (op := .sndW) (f := f₁ + 1) he (le_refl _)
  have hp := evalProg_binary_of (op := .pairW) (f := 2 * f₁ + 3 * v.length + 8) h1 h2
    (by simp [binOpCost, evalUnaryOp]; omega)
  have hq := evalProg_binary_of (op := .eqWord) (f := 3 * f₁ + 7 * v.length + 16) hp he
    (by simp [binOpCost]; omega)
  exact ⟨_, (evalProg_steps_le_fuel hq).2, by simpa [isPairProg, evalUnaryOp, evalBinOp] using hq⟩

private theorem add_step_le {a c n : Nat} (h : a + 1 ≤ c) :
    a + n * c + 1 ≤ (n + 1) * c := by
  rw [Nat.add_mul, Nat.one_mul]; omega

/-- Failure sentinel for `ttCheckStep`. -/
private abbrev ttFailE : OracleProg := .pairE (.pairE (.const []) (.const [])) (.const [])

/-- Inner branch of `ttCheckStep` when `remQ` is a valid pair. -/
private abbrev ttCheckQTrue (pChk2 : OracleProg) : OracleProg :=
  .ite (isPairProg (.sndE (.fstE (.var 1))))
    (.ite (.letE (.pairE (.fstE (.fstE (.fstE (.var 1)))) (.fstE (.sndE (.fstE (.var 1)))))
        (clampVars 1 pChk2))
      (.pairE (.pairE (.sndE (.fstE (.fstE (.var 1)))) (.sndE (.sndE (.fstE (.var 1))))) (.const [true]))
      ttFailE)
    ttFailE

/-- Inner branch of `ttCheckStep` when `remQ` is not a pair. -/
private abbrev ttCheckQFalse : OracleProg :=
  .ite (.eqWord (.sndE (.fstE (.var 1))) (.const [])) (.var 1) ttFailE

/-- Lockstep verifier step checking `var 0 = pairWord qs1 w2list` against `pChk2`. -/
def ttCheckStep (pChk2 : OracleProg) : OracleProg :=
  .ite (.sndE (.var 1))
    (.ite (isPairProg (.fstE (.fstE (.var 1)))) (ttCheckQTrue pChk2) ttCheckQFalse)
    ttFailE

/-- Full lockstep verifier over `var 0 = pairWord qs1 w2list`. -/
def ttCheckProg (pChk2 : OracleProg) : OracleProg :=
  .letE (.loopBits (.var 0) (.pairE (.var 0) (.const [true])) (ttCheckStep pChk2))
    (.ite (.sndE (.var 0))
      (.ite (isPairProg (.fstE (.fstE (.var 0))))
        (.const [])
        (.ite (.eqWord (.sndE (.fstE (.var 0))) (.const [])) (.const [true]) (.const [])))
      (.const []))

private theorem evalLoop_ttCheck_false (f : Nat) (xs remQ remW : Word) (pChk2 : OracleProg)
    (env : List Word) (res : Word) (s : Nat)
    (h : evalLoop f xs (pairWord (pairWord remQ remW) []) (ttCheckStep pChk2) emptyOracle env =
      some (res, s)) : sndWord res = [] := by
  induction xs generalizing f remQ remW s with
  | nil => simp [evalLoop] at h; rcases h with ⟨rfl, _⟩; simp
  | cons b bs ih =>
      cases f with
      | zero => simp [evalLoop] at h
      | succ g =>
          simp only [evalLoop] at h; split at h <;> [simp at h; split at h <;> [simp at h; skip]]
          rename_i _ acc' s₁ h1 _ vr s₂ h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, _⟩
          let env1 := [b] :: pairWord (pairWord remQ remW) [] :: env
          have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle env1 = some ([], 2) := by
            simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1) (by omega)
          have hfail := evalProg_binary_of (op := .pairW) (f := 12)
            (evalProg_binary_of (op := .pairW) (f := 6)
              (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle env1)
              (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle env1) (by simp [binOpCost]))
            (evalProg_const_of (w := []) (f :=
              1) (by simp) emptyOracle env1) (by simp [binOpCost, evalBinOp, pairWord_length])
          have hdet := evalProg_ite_of (f := 18)
            (t := .ite (isPairProg (.fstE (.fstE (.var 1)))) (ttCheckQTrue pChk2) ttCheckQFalse) hsnd
            (by simpa [wordToBool, evalBinOp, ttFailE] using hfail) (by omega)
          have heq : acc' = pairWord (pairWord [] []) [] := (evalProg_det h1 hdet).1
          subst acc'; exact ih (g - s₁) [] [] s₂ h2

private theorem evalLoop_ttCheck_sound {pChk2 : OracleProg} {pb2 : PolyBound} {Chk2 : Lang}
    (h2 : DecidesInPoly pChk2 emptyOracle pb2 Chk2) :
    ∀ (xs remQ remW acc : Word) (f s : Nat) (env : List Word),
      evalLoop f xs (pairWord (pairWord remQ remW) [true]) (ttCheckStep pChk2) emptyOracle env =
        some (acc, s) →
      wordToBool (sndWord acc) = true →
      unpairWord (fstWord (fstWord acc)) = none →
      sndWord (fstWord acc) = [] →
      ∃ ws2 : List Word, remW = encodeWordList ws2 ∧
        ws2.length = (decodeWordListAux xs.length remQ).length ∧
        ∀ i, i < ws2.length →
          Chk2 (pairWord ((decodeWordListAux xs.length remQ).getD i []) (ws2.getD i [])) = true := by
  intro xs; induction xs with
  | nil =>
      intro remQ remW acc f s env hL _ _ hremW
      simp [evalLoop] at hL; rcases hL with ⟨rfl, _⟩
      simp only [fstWord_pairWord, sndWord_pairWord] at hremW
      exact ⟨[], hremW, by simp [decodeWordListAux], fun i hi => by simp at hi⟩
  | cons b bs ih =>
      intro remQ remW acc f s env hL hsndT hu' hremW
      cases f with
      | zero => simp [evalLoop] at hL
      | succ g =>
          simp only [evalLoop] at hL; split at hL <;> [simp at hL; split at hL <;> [simp at hL; skip]]
          rename_i _ acc' s₁ h1 _ vr s₂ h2L
          simp only [Option.some.injEq, Prod.mk.injEq] at hL; rcases hL with ⟨rfl, _⟩
          let env1 := [b] :: pairWord (pairWord remQ remW) [true] :: env
          have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle env1 = some ([true], 2) := by
            simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1) (by omega)
          have hqE : evalProg 3 (.fstE (.fstE (.var 1))) emptyOracle env1 = some (remQ, 3) := by
            have h1' := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
              1) (by omega) 1 emptyOracle env1) (by omega)
            simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) h1' (by omega)
          have hwE : evalProg 3 (.sndE (.fstE (.var 1))) emptyOracle env1 = some (remW, 3) := by
            have h1' := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
              1) (by omega) 1 emptyOracle env1) (by omega)
            simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) h1' (by omega)
          rcases evalProg_isPair_of hqE with ⟨_, _, hispQ⟩
          rcases evalProg_isPair_of hwE with ⟨_, _, hispW⟩
          have hfail := evalProg_binary_of (op := .pairW) (f := 12)
            (evalProg_binary_of (op := .pairW) (f := 6)
              (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle env1)
              (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle env1) (by simp [binOpCost]))
            (evalProg_const_of (w := []) (f :=
              1) (by simp) emptyOracle env1) (by simp [binOpCost, evalBinOp, pairWord_length])
          simp only [evalBinOp] at hfail
          cases huQ : unpairWord remQ with
          | none =>
              have hbfQ : (pairWord (fstWord remQ) (sndWord remQ) == remQ) = false :=
                Bool.eq_false_iff.mpr fun ht => by
                  rcases (isPair_iff remQ).mp ht with ⟨_, _, hu⟩; rw [huQ] at hu; cases hu
              have heqW := evalProg_binary_of (op := .eqWord) (f := remW.length + 10) hwE
                (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle env1) (by simp [binOpCost])
              cases hwn : (remW == []) with
              | false =>
                  have hiW := evalProg_ite_of (f := remW.length + 26) (t := .var 1) heqW
                    (by simpa [evalBinOp, wordToBool, hwn] using hfail) (by omega)
                  have hiQ := evalProg_ite_of (f := 7 * remQ.length + remW.length + 60) (t := ttCheckQTrue pChk2) hispQ
                    (by simpa [wordToBool, hbfQ] using hiW) (by omega)
                  have hdet := evalProg_ite_of (f := 7 * remQ.length + remW.length + 66) (f' := ttFailE) hsnd
                    (by simpa [wordToBool] using hiQ) (by omega)
                  have heq : acc' = pairWord (pairWord [] []) [] := (evalProg_det h1 hdet).1
                  subst acc'; have := evalLoop_ttCheck_false _ _ _ _ _ _ _ _ h2L
                  rw [this] at hsndT; simp [wordToBool] at hsndT
              | true =>
                  have hrw : remW = [] := eq_of_beq hwn
                  subst hrw
                  exact ⟨[], rfl, by simp [decodeWordListAux, huQ], fun i hi => by simp at hi⟩
          | some pQ =>
              rcases pQ with ⟨qHd, qTl⟩
              have hq_eq : remQ = pairWord qHd qTl := unpairWord_sound huQ
              have hbtQ : (pairWord (fstWord remQ) (sndWord remQ) == remQ) = true :=
                (isPair_iff remQ).mpr ⟨qHd, qTl, huQ⟩
              cases huW : unpairWord remW with
              | none =>
                  have hbfW : (pairWord (fstWord remW) (sndWord remW) == remW) = false :=
                    Bool.eq_false_iff.mpr fun ht => by
                      rcases (isPair_iff remW).mp ht with ⟨_, _, hu⟩; rw [huW] at hu; cases hu
                  have hiW := evalProg_ite_of (f := 7 * remW.length + 45)
                    (t := .ite (.letE (.pairE (.fstE (.fstE (.fstE (.var 1)))) (.fstE (.sndE (.fstE (.var 1)))))
                      (clampVars 1 pChk2))
                      (.pairE (.pairE (.sndE (.fstE (.fstE (.var 1)))) (.sndE (.sndE (.fstE (.var 1)))))
                        (.const [true])) ttFailE)
                    hispW (by simpa [wordToBool, hbfW] using hfail) (by omega)
                  have hiQ := evalProg_ite_of (f := 7 * remQ.length + 7 * remW.length + 80) (f' := ttCheckQFalse) hispQ
                    (by simpa [wordToBool, hbtQ] using hiW) (by omega)
                  have hdet := evalProg_ite_of (f := 7 * remQ.length + 7 * remW.length + 86) (f' := ttFailE) hsnd
                    (by simpa [wordToBool] using hiQ) (by omega)
                  have heq : acc' = pairWord (pairWord [] []) [] := (evalProg_det h1 hdet).1
                  subst acc'; have := evalLoop_ttCheck_false _ _ _ _ _ _ _ _ h2L
                  rw [this] at hsndT; simp [wordToBool] at hsndT
              | some pW =>
                  rcases pW with ⟨wHd, wTl⟩
                  have hw_eq : remW = pairWord wHd wTl := unpairWord_sound huW
                  have hbtW : (pairWord (fstWord remW) (sndWord remW) == remW) = true :=
                    (isPair_iff remW).mpr ⟨wHd, wTl, huW⟩
                  have hqHdE : evalProg 4 (.fstE (.fstE (.fstE (.var 1)))) emptyOracle env1 = some (qHd, 4) := by
                    simpa [evalUnaryOp, hq_eq] using evalProg_unary_of (op := .fstW) (f := 4) hqE (by omega)
                  have hwHdE : evalProg 4 (.fstE (.sndE (.fstE (.var 1)))) emptyOracle env1 = some (wHd, 4) := by
                    simpa [evalUnaryOp, hw_eq] using evalProg_unary_of (op := .fstW) (f := 4) hwE (by omega)
                  have hprQW := evalProg_binary_of (op := .pairW) (f := 2 * qHd.length + wHd.length + 14) hqHdE hwHdE
                    (by simp [binOpCost]; omega)
                  simp only [evalBinOp] at hprQW
                  rcases h2 (pairWord qHd wHd) with ⟨v2, s2, hv2, hchk2⟩
                  have hletC := evalProg_letE_of (f :=
                    pb2.eval (pairWord qHd wHd).length + 2 * qHd.length + wHd.length + 18)
                    hprQW (by rw [evalProg_clamp1_cons]; exact hv2) (by omega)
                  cases hcv : Chk2 (pairWord qHd wHd) with
                  | false =>
                      have hiC := evalProg_ite_of (f :=
                        pb2.eval (pairWord qHd wHd).length + 2 * qHd.length + wHd.length + 34)
                        (t := .pairE (.pairE (.sndE (.fstE (.fstE (.var 1)))) (.sndE (.sndE (.fstE (.var 1)))))
                          (.const [true]))
                        hletC (by simp only [hchk2, hcv, ↓reduceIte, Bool.false_eq_true]; exact hfail) (by omega)
                      have hiW := evalProg_ite_of (f :=
                        pb2.eval (pairWord qHd wHd).length + 2 * qHd.length + wHd.length + 7 * remW.length + 66)
                        (f' := ttFailE) hispW (by simp only [wordToBool, hbtW, ↓reduceIte]; exact hiC) (by omega)
                      have hiQ := evalProg_ite_of (f :=
                        pb2.eval (pairWord qHd wHd).length + 2 * qHd.length + wHd.length + 7 * remW.length +
                          7 * remQ.length + 100)
                        (f' := ttCheckQFalse) hispQ (by simp only [wordToBool, hbtQ, ↓reduceIte]; exact hiW) (by omega)
                      have hdet := evalProg_ite_of (f :=
                        pb2.eval (pairWord qHd wHd).length + 2 * qHd.length + wHd.length + 7 * remW.length +
                          7 * remQ.length + 106)
                        (f' := ttFailE) hsnd (by simp only [wordToBool, ↓reduceIte]; exact hiQ) (by omega)
                      have heq : acc' = pairWord (pairWord [] []) [] := (evalProg_det h1 hdet).1
                      subst acc'; have := evalLoop_ttCheck_false _ _ _ _ _ _ _ _ h2L
                      rw [this] at hsndT; simp [wordToBool] at hsndT
                  | true =>
                      have hqTlE : evalProg 4 (.sndE (.fstE (.fstE (.var 1)))) emptyOracle env1 = some (qTl, 4) := by
                        simpa [evalUnaryOp, hq_eq] using evalProg_unary_of (op := .sndW) (f := 4) hqE (by omega)
                      have hwTlE : evalProg 4 (.sndE (.sndE (.fstE (.var 1)))) emptyOracle env1 = some (wTl, 4) := by
                        simpa [evalUnaryOp, hw_eq] using evalProg_unary_of (op := .sndW) (f := 4) hwE (by omega)
                      have hnxt := evalProg_binary_of (op := .pairW) (f := 6 * qTl.length + 3 * wTl.length + 30)
                        (evalProg_binary_of (op := .pairW) (f := 2 * qTl.length + wTl.length + 14) hqTlE hwTlE
                          (by simp [binOpCost]; omega))
                        (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle env1)
                        (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
                      simp only [evalBinOp] at hnxt
                      have hiC := evalProg_ite_of (f :=
                        pb2.eval (pairWord qHd wHd).length + 2 * qHd.length + wHd.length + 6 * qTl.length +
                          3 * wTl.length + 52)
                        (f' := ttFailE) hletC (by simp only [hchk2, hcv, ↓reduceIte]; exact hnxt) (by omega)
                      have hiW := evalProg_ite_of (f :=
                        pb2.eval (pairWord qHd wHd).length + 2 * qHd.length + wHd.length + 6 * qTl.length +
                          3 * wTl.length + 7 * remW.length + 86)
                        (f' := ttFailE) hispW (by simp only [wordToBool, hbtW, ↓reduceIte]; exact hiC) (by omega)
                      have hiQ := evalProg_ite_of (f :=
                        pb2.eval (pairWord qHd wHd).length + 2 * qHd.length + wHd.length + 6 * qTl.length +
                          3 * wTl.length + 7 * remW.length + 7 * remQ.length + 120)
                        (f' := ttCheckQFalse) hispQ (by simp only [wordToBool, hbtQ, ↓reduceIte]; exact hiW) (by omega)
                      have hdet := evalProg_ite_of (f :=
                        pb2.eval (pairWord qHd wHd).length + 2 * qHd.length + wHd.length + 6 * qTl.length +
                          3 * wTl.length + 7 * remW.length + 7 * remQ.length + 126)
                        (f' := ttFailE) hsnd (by simp only [wordToBool, ↓reduceIte]; exact hiQ) (by omega)
                      have heq : acc' = pairWord (pairWord qTl wTl) [true] := (evalProg_det h1 hdet).1
                      subst acc'
                      rcases ih qTl wTl vr (g - s₁) s₂ env h2L hsndT hu' hremW with ⟨ws2', rfl, hlen', hall'⟩
                      refine ⟨wHd :: ws2', hw_eq, by simp [decodeWordListAux, huQ, hlen'], fun i hi => ?_⟩
                      cases i with
                      | zero => simp [decodeWordListAux, huQ, hcv]
                      | succ j => simpa [decodeWordListAux, huQ] using hall' j (by simp at hi; omega)

private theorem decodeWordListAux_eq_of_le :
    ∀ (k₁ k₂ : Nat) (w : Word), w.length ≤ k₁ → w.length ≤ k₂ →
      decodeWordListAux k₁ w = decodeWordListAux k₂ w := by
  intro k₁; induction k₁ with
  | zero =>
      intro k₂ w h1 _; have h0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h1)
      subst h0; cases k₂ <;> simp [decodeWordListAux, unpairWord, parseUnary]
  | succ k₁ ih =>
      intro k₂ w h1 h2; cases k₂ with
      | zero =>
          have h0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h2)
          subst h0; simp [decodeWordListAux, unpairWord, parseUnary]
      | succ k₂ =>
          simp only [decodeWordListAux]; cases hu : unpairWord w with
          | none => rfl
          | some p =>
              rcases p with ⟨hd, tl⟩; have hlt := sndWord_length_lt_of_unpair hu
              simp only [List.cons.injEq, true_and]; exact ih k₂ tl (by omega) (by omega)

private theorem evalLoop_ttCheck_complete {pChk2 : OracleProg} {pb2 : PolyBound} {Chk2 : Lang}
    (h2 : DecidesInPoly pChk2 emptyOracle pb2 Chk2) (M : Nat) :
    ∀ (xs remQ : Word) (ws2 : List Word) (env : List Word),
      remQ.length ≤ M → (encodeWordList ws2).length ≤ M → remQ.length ≤ xs.length →
      ws2.length = (decodeWordListAux xs.length remQ).length →
      (∀ i, i < ws2.length →
        Chk2 (pairWord ((decodeWordListAux xs.length remQ).getD i []) (ws2.getD i [])) = true) →
      ∃ remQ' s, unpairWord remQ' = none ∧ remQ'.length ≤ M ∧
        s ≤ xs.length * (pb2.eval (3 * M + 1) + 30 * M + 160) ∧
        evalLoop (xs.length * (pb2.eval (3 * M + 1) + 30 * M + 160)) xs
          (pairWord (pairWord remQ (encodeWordList ws2)) [true])
          (ttCheckStep pChk2) emptyOracle env =
          some (pairWord (pairWord remQ' []) [true], s) := by
  intro xs; induction xs with
  | nil =>
      intro remQ ws2 env _ _ hqx hlen _
      have hr0 : remQ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hqx)
      have hw0 : ws2 = [] := List.eq_nil_of_length_eq_zero (by simpa [decodeWordListAux] using hlen)
      subst hr0; subst hw0
      exact ⟨[], 0, by simp [unpairWord, parseUnary], by simp, by simp, by simp [evalLoop, encodeWordList]⟩
  | cons b bs ih =>
      intro remQ ws2 env hqM hwM hqx hlen hall
      let env1 := [b] :: pairWord (pairWord remQ (encodeWordList ws2)) [true] :: env
      have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle env1 = some ([true], 2) := by
        simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
          (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1) (by omega)
      have hqE : evalProg 3 (.fstE (.fstE (.var 1))) emptyOracle env1 = some (remQ, 3) := by
        have h1' := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
          1) (by omega) 1 emptyOracle env1) (by omega)
        simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) h1' (by omega)
      have hwE : evalProg 3 (.sndE (.fstE (.var 1))) emptyOracle env1 = some (encodeWordList ws2, 3) := by
        have h1' := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
          1) (by omega) 1 emptyOracle env1) (by omega)
        simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) h1' (by omega)
      rcases evalProg_isPair_of hqE with ⟨_, _, hispQ⟩
      rcases evalProg_isPair_of hwE with ⟨_, _, hispW⟩
      cases huQ : unpairWord remQ with
      | none =>
          have hw0 : ws2 = [] := List.eq_nil_of_length_eq_zero (by simpa [decodeWordListAux, huQ] using hlen)
          subst hw0
          have hbfQ : (pairWord (fstWord remQ) (sndWord remQ) == remQ) = false :=
            Bool.eq_false_iff.mpr fun ht => by rcases (isPair_iff remQ).mp ht with ⟨_, _, hu⟩; rw [huQ] at hu; cases hu
          have heqW := evalProg_binary_of (op := .eqWord) (f := 10) hwE
            (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle env1) (by simp [binOpCost])
          have hiW := evalProg_ite_of (f := 16) (f' := ttFailE) heqW
            (by
              simpa [evalBinOp, encodeWordList, wordToBool, env1] using
                evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1)
            (by omega)
          have hiQ := evalProg_ite_of (f := 7 * M + 50) (t := ttCheckQTrue pChk2) hispQ
            (by simpa [wordToBool, hbfQ] using hiW) (by omega)
          have hst := evalProg_ite_of (f := 7 * M + 56) (f' := ttFailE) hsnd
            (by simpa [wordToBool] using hiQ) (by omega)
          have hstay : ∀ (ys : Word), ∃ s', s' ≤ ys.length * (7 * M + 60) ∧
              evalLoop (ys.length * (7 * M + 60)) ys (pairWord (pairWord remQ []) [true])
                (ttCheckStep pChk2) emptyOracle env = some (pairWord (pairWord remQ []) [true], s') := by
            intro ys; induction ys with
            | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
            | cons c cs ihy =>
                let envY := [c] :: pairWord (pairWord remQ []) [true] :: env
                have hsndY : evalProg 2 (.sndE (.var 1)) emptyOracle envY = some ([true], 2) := by
                  simpa [envY, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
                    (evalProg_var_of (f := 1) (by omega) 1 emptyOracle envY) (by omega)
                have hqEY : evalProg 3 (.fstE (.fstE (.var 1))) emptyOracle envY = some (remQ, 3) := by
                  have h1' := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                    1) (by omega) 1 emptyOracle envY) (by omega)
                  simpa [envY, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) h1' (by omega)
                have hwEY : evalProg 3 (.sndE (.fstE (.var 1))) emptyOracle envY = some ([], 3) := by
                  have h1' := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                    1) (by omega) 1 emptyOracle envY) (by omega)
                  simpa [envY, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) h1' (by omega)
                rcases evalProg_isPair_of hqEY with ⟨_, _, hispQY⟩
                have heqWY := evalProg_binary_of (op := .eqWord) (f := 10) hwEY
                  (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle envY) (by simp [binOpCost])
                have hiWY := evalProg_ite_of (f := 16) (f' := ttFailE) heqWY
                  (by
                    simpa [evalBinOp, wordToBool, envY] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle envY)
                  (by omega)
                have hiQY := evalProg_ite_of (f := 7 * M + 50) (t := ttCheckQTrue pChk2) hispQY
                  (by simpa [wordToBool, hbfQ] using hiWY) (by omega)
                have hstY := evalProg_ite_of (f := 7 * M + 56) (f' := ttFailE) hsndY
                  (by simpa [wordToBool] using hiQY) (by omega)
                rcases ihy with ⟨sy, _, hsy⟩
                have hresY := evalLoop_cons_of (f := (cs.length + 1) * (7 * M + 60)) hstY hsy (by nlinarith)
                exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hresY, hresY⟩
          rcases hstay bs with ⟨s₂, _, he₂⟩
          have hres := evalLoop_cons_of (f := (bs.length + 1) * (pb2.eval (3 * M + 1) + 30 * M + 160))
            (by simpa [ttCheckStep] using hst)
            (evalLoop_mono (f₂ := bs.length * (pb2.eval (3 * M + 1) + 30 * M + 160)) (by nlinarith) he₂)
            (by nlinarith)
          exact ⟨remQ, _, huQ, hqM, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
            by simpa [List.length_cons, encodeWordList] using hres⟩
      | some pQ =>
          rcases pQ with ⟨qHd, qTl⟩
          have hq_eq : remQ = pairWord qHd qTl := unpairWord_sound huQ
          have hqTl_lt : qTl.length < remQ.length := sndWord_length_lt_of_unpair huQ
          have hqHd_lt : qHd.length < remQ.length := by rw [hq_eq, pairWord_length]; omega
          have hbtQ : (pairWord (fstWord remQ) (sndWord remQ) == remQ) = true := (isPair_iff remQ).mpr ⟨qHd, qTl, huQ⟩
          cases ws2 with
          | nil => simp [decodeWordListAux, huQ] at hlen
          | cons wHd ws2' =>
              have hwTl_le : (encodeWordList ws2').length ≤ M := by
                simp only [encodeWordList, pairWord_length] at hwM; omega
              have hwHd_lt : wHd.length < (encodeWordList (wHd :: ws2')).length := by
                simp only [encodeWordList, pairWord_length]; omega
              have hbtW : (pairWord (fstWord (encodeWordList (wHd :: ws2'))) (sndWord (encodeWordList (wHd :: ws2'))) ==
                  encodeWordList (wHd :: ws2')) = true := by simp [encodeWordList]
              have hqHdE : evalProg 4 (.fstE (.fstE (.fstE (.var 1)))) emptyOracle env1 = some (qHd, 4) := by
                simpa [evalUnaryOp, hq_eq] using evalProg_unary_of (op := .fstW) (f := 4) hqE (by omega)
              have hwHdE : evalProg 4 (.fstE (.sndE (.fstE (.var 1)))) emptyOracle env1 = some (wHd, 4) := by
                simpa [evalUnaryOp, encodeWordList] using evalProg_unary_of (op := .fstW) (f := 4) hwE (by omega)
              have hprQW := evalProg_binary_of (op := .pairW) (f := 3 * M + 14) hqHdE hwHdE
                (by simp [binOpCost]; omega)
              simp only [evalBinOp] at hprQW
              have hcv : Chk2 (pairWord qHd wHd) = true := by
                simpa [decodeWordListAux, huQ] using hall 0 (by simp)
              rcases h2 (pairWord qHd wHd) with ⟨v2, s2, hv2, hchk2⟩
              have hpb2_le : pb2.eval (pairWord qHd wHd).length ≤ pb2.eval (3 * M + 1) :=
                pb2.eval_mono (by rw [pairWord_length]; omega)
              have hletC := evalProg_letE_of (f := pb2.eval (3 * M + 1) + 3 * M + 18) hprQW
                (by rw [evalProg_clamp1_cons]; exact evalProg_mono hpb2_le hv2) (by omega)
              have hqTlE : evalProg 4 (.sndE (.fstE (.fstE (.var 1)))) emptyOracle env1 = some (qTl, 4) := by
                simpa [evalUnaryOp, hq_eq] using evalProg_unary_of (op := .sndW) (f := 4) hqE (by omega)
              have hwTlE : evalProg 4 (.sndE (.sndE (.fstE (.var 1)))) emptyOracle env1 =
                some (encodeWordList ws2', 4) := by
                simpa [evalUnaryOp, encodeWordList] using evalProg_unary_of (op := .sndW) (f := 4) hwE (by omega)
              have hnxt := evalProg_binary_of (op := .pairW) (f := 9 * M + 30)
                (evalProg_binary_of (op := .pairW) (f := 3 * M + 14) hqTlE hwTlE (by simp [binOpCost]; omega))
                (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle env1)
                (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
              simp only [evalBinOp] at hnxt
              have hiC := evalProg_ite_of (f := pb2.eval (3 * M + 1) + 12 * M + 52) (f' := ttFailE) hletC
                (by simp only [hchk2, hcv, ↓reduceIte]; exact hnxt) (by omega)
              have hiW := evalProg_ite_of (f := pb2.eval (3 * M + 1) + 19 * M + 86) (f' := ttFailE) hispW
                (by simp only [wordToBool, hbtW, ↓reduceIte]; exact hiC) (by omega)
              have hiQ := evalProg_ite_of (f := pb2.eval (3 * M + 1) + 26 * M + 120) (f' := ttCheckQFalse) hispQ
                (by simp only [wordToBool, hbtQ, ↓reduceIte]; exact hiW) (by omega)
              have hst := evalProg_ite_of (f := pb2.eval (3 * M + 1) + 26 * M + 126) (f' := ttFailE) hsnd
                (by simp only [wordToBool, ↓reduceIte]; exact hiQ) (by omega)
              rcases ih qTl ws2' env (by omega) hwTl_le (by simp at hqx; omega)
                (by simp [decodeWordListAux, huQ] at hlen; exact hlen)
                (fun i hi => by simpa [decodeWordListAux, huQ] using hall (i + 1) (by simp; omega))
                with ⟨remQ', s₂, hu', hq'M, _, he₂⟩
              have hres := evalLoop_cons_of (f := (bs.length + 1) * (pb2.eval (3 * M + 1) + 30 * M + 160))
                hst he₂ (by nlinarith)
              exact ⟨remQ', _, hu', hq'M, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, hres⟩

/-- Polynomial-time lockstep checker over `pairWord qs1 w2list`. -/
private theorem ttCheck_inP {pChk2 : OracleProg} {pb2 : PolyBound} {Chk2 : Lang}
    (h2 : DecidesInPoly pChk2 emptyOracle pb2 Chk2) :
    ∃ (L : Lang), InP L ∧
      (∀ qs1 w2list, L (pairWord qs1 w2list) = true →
        ∃ ws2 : List Word, w2list = encodeWordList ws2 ∧
          ws2.length = (decodeWordList qs1).length ∧
          ∀ i, i < ws2.length → Chk2 (pairWord ((decodeWordList qs1).getD i []) (ws2.getD i [])) = true) ∧
      (∀ qs1 (ws2 : List Word), ws2.length = (decodeWordList qs1).length →
        (∀ i, i < ws2.length → Chk2 (pairWord ((decodeWordList qs1).getD i []) (ws2.getD i [])) = true) →
        L (pairWord qs1 (encodeWordList ws2)) = true) := by
  let pb3 : PolyBound := ⟨4, 1⟩
  let pbStep : PolyBound := (pb2.comp pb3).add (PolyBound.linear 200)
  let pbClock : PolyBound := ((PolyBound.linear 2).mul pbStep).add (PolyBound.linear 20)
  let L : Lang := fun z =>
    match evalProg (pbClock.eval z.length) (ttCheckProg pChk2) emptyOracle [z] with
    | some (res, _) => wordToBool res | none => false
  refine ⟨L, simClock_inP (ttCheckProg pChk2) pbClock, fun qs1 w2list hL => ?_, fun qs1 ws2 hlen hall => ?_⟩
  · dsimp only [L] at hL
    let z := pairWord qs1 w2list
    cases he : evalProg (pbClock.eval z.length) (ttCheckProg pChk2) emptyOracle [z] with
    | none => rw [he] at hL; simp at hL
    | some pr =>
        rcases pr with ⟨res, _⟩; rw [he] at hL; dsimp only at hL
        cases hf0 : pbClock.eval z.length with
        | zero => rw [hf0] at he; simp [ttCheckProg, evalProg] at he
        | succ g0 =>
            rw [hf0] at he; simp only [ttCheckProg, evalProg] at he
            split at he <;> [simp at he; split at he <;> [simp at he; skip]]
            rename_i _ acc sL hlb _ vr sr hpost
            simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, _⟩
            cases g0 with
            | zero => simp [evalProg] at hlb
            | succ g1 =>
                simp only [evalProg] at hlb
                split at hlb <;> [simp at hlb; split at hlb <;> [simp at hlb; split at hlb <;> [simp at hlb; skip]]]
                rename_i _ vxs s1 hx _ vini s2 hi _ vres sl hloop
                simp only [Option.some.injEq, Prod.mk.injEq] at hlb; rcases hlb with ⟨rfl, _⟩
                have hxeq : vxs = z := (evalProg_det hx (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z])).1
                subst vxs
                have hidet := evalProg_binary_of (op := .pairW) (f := 2 * z.length + 10)
                  (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z])
                  (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle [z]) (by simp [binOpCost]; omega)
                have hieq : vini = pairWord z [true] := by simpa [evalBinOp] using (evalProg_det hi hidet).1
                subst vini
                -- From hpost returning truthy res, we extract acc = pairWord (pairWord remQ' []) [true] with unpairWord
                -- remQ' = none
                have hsnd0 : evalProg 2 (.sndE (.var 0)) emptyOracle [vres, z] = some (sndWord vres, 2) := by
                  simpa [evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
                    (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [vres, z]) (by omega)
                have hsnd_t : wordToBool (sndWord vres) = true := by
                  by_contra hsf; have hsf' : wordToBool (sndWord vres) = false := by
                    cases h : wordToBool (sndWord vres) <;> simp_all
                  have hdet := evalProg_ite_of (f := 6)
                    (t := .ite (isPairProg (.fstE (.fstE (.var 0)))) (.const [])
                      (.ite (.eqWord (.sndE (.fstE (.var 0))) (.const [])) (.const [true]) (.const [])))
                    hsnd0 (by
                      simpa [hsf'] using evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle [vres, z])
                    (by omega)
                  have := (evalProg_det hpost hdet).1; subst this; simp [wordToBool] at hL
                have hq0 : evalProg 3 (.fstE (.fstE (.var 0))) emptyOracle [vres, z] =
                  some (fstWord (fstWord vres), 3) := by
                  have u := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                    1) (by omega) 0 emptyOracle [vres, z]) (by omega)
                  simpa [evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
                have hw0 : evalProg 3 (.sndE (.fstE (.var 0))) emptyOracle [vres, z] =
                  some (sndWord (fstWord vres), 3) := by
                  have u := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                    1) (by omega) 0 emptyOracle [vres, z]) (by omega)
                  simpa [evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
                rcases evalProg_isPair_of hq0 with ⟨_, _, hisp0⟩
                have hu' : unpairWord (fstWord (fstWord vres)) = none := by
                  cases hu : unpairWord (fstWord (fstWord vres)) with
                  | none => rfl
                  | some p =>
                      have hbt : (pairWord (fstWord (fstWord (fstWord vres))) (sndWord (fstWord (fstWord vres))) ==
                          fstWord (fstWord vres)) = true := (isPair_iff _).mpr ⟨p.1, p.2, hu⟩
                      have hi2 := evalProg_ite_of (f := 7 * (fstWord (fstWord vres)).length + 45)
                        (f' := .ite (.eqWord (.sndE (.fstE (.var 0))) (.const [])) (.const [true]) (.const []))
                        hisp0 (by
                          simpa [wordToBool, hbt] using
                            evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle [vres, z])
                        (by omega)
                      have hdet := evalProg_ite_of (f := 7 * (fstWord (fstWord vres)).length + 52) (f' := .const [])
                        hsnd0 (by simpa [hsnd_t] using hi2) (by omega)
                      have := (evalProg_det hpost hdet).1; subst this; simp [wordToBool] at hL
                have hremW : sndWord (fstWord vres) = [] := by
                  by_contra hne
                  have hnf : (sndWord (fstWord vres) == []) = false :=
                    Bool.eq_false_iff.mpr fun ht => hne (eq_of_beq ht)
                  have hbf : (pairWord (fstWord (fstWord (fstWord vres))) (sndWord (fstWord (fstWord vres))) ==
                      fstWord (fstWord vres)) = false :=
                    Bool.eq_false_iff.mpr fun ht => by
                      rcases (isPair_iff _).mp ht with ⟨_, _, hu⟩; rw [hu'] at hu; cases hu
                  have heq0 := evalProg_binary_of (op := .eqWord) (f := (sndWord (fstWord vres)).length + 10) hw0
                    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle [vres, z]) (by simp [binOpCost])
                  have hi3 := evalProg_ite_of (f := (sndWord (fstWord vres)).length + 16) (t := .const [true]) heq0
                    (by
                      simpa [evalBinOp, wordToBool, hnf] using
                        evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle [vres, z])
                    (by omega)
                  have hi2 := evalProg_ite_of (f :=
                    7 * (fstWord (fstWord vres)).length + (sndWord (fstWord vres)).length + 55)
                    (t := .const []) hisp0 (by simpa [wordToBool, hbf] using hi3) (by omega)
                  have hdet := evalProg_ite_of (f :=
                    7 * (fstWord (fstWord vres)).length + (sndWord (fstWord vres)).length + 62)
                    (f' := .const []) hsnd0 (by simpa [hsnd_t] using hi2) (by omega)
                  have := (evalProg_det hpost hdet).1; subst this; simp [wordToBool] at hL
                have hdec_eq : decodeWordListAux z.length qs1 = decodeWordList qs1 :=
                  decodeWordListAux_eq_of_le z.length qs1.length qs1 (by simp [z, pairWord_length]; omega) (le_refl _)
                simpa [hdec_eq] using evalLoop_ttCheck_sound h2 z qs1 w2list vres (g1 - s1 - s2) sl [z]
                  hloop hsnd_t hu' hremW
  · -- Completeness
    let z := pairWord qs1 (encodeWordList ws2)
    have hqM : qs1.length ≤ z.length := by simp [z, pairWord_length]; omega
    have hwM : (encodeWordList ws2).length ≤ z.length := by simp [z, pairWord_length]; omega
    have hdec_eq : decodeWordListAux z.length qs1 = decodeWordList qs1 :=
      decodeWordListAux_eq_of_le z.length qs1.length qs1 hqM (le_refl _)
    rcases evalLoop_ttCheck_complete h2 z.length z qs1 ws2 [z] hqM hwM hqM
      (by rw [hdec_eq]; exact hlen) (by rw [hdec_eq]; exact hall) with ⟨remQ', sL, hu', hq'M, _, hL⟩
    have hstep_le : pb2.eval (3 * z.length + 1) + 30 * z.length + 160 ≤ pbStep.eval z.length := by
      have h3m : 3 * z.length + 1 ≤ pb3.eval z.length := by simp [pb3, PolyBound.eval]; omega
      have hc := le_trans (pb2.eval_mono h3m) (pb2.le_comp pb3 z.length)
      have ha := (pb2.comp pb3).le_add (PolyBound.linear 200) z.length
      simp only [PolyBound.eval_linear] at ha; dsimp only [pbStep]; omega
    have hv0 := evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]
    have hinit := evalProg_binary_of (op := .pairW) (f := 2 * z.length + 10) hv0
      (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle [z]) (by simp [binOpCost]; omega)
    have hL' : evalLoop (z.length * pbStep.eval z.length) z (pairWord z [true])
        (ttCheckStep pChk2) emptyOracle [z] = some (pairWord (pairWord remQ' []) [true], sL) :=
      evalLoop_mono (by nlinarith) hL
    have hlb := evalProg_loopBits_of (f := (z.length + 1) * pbStep.eval z.length + 2 * z.length + 16)
      hv0 (by simpa [evalBinOp] using hinit) hL' (by nlinarith)
    let accW := pairWord (pairWord remQ' []) [true]
    have hsnd0 : evalProg 2 (.sndE (.var 0)) emptyOracle [accW, z] = some ([true], 2) := by
      simpa [accW, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [accW, z]) (by omega)
    have hq0 : evalProg 3 (.fstE (.fstE (.var 0))) emptyOracle [accW, z] = some (remQ', 3) := by
      have u := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
        1) (by omega) 0 emptyOracle [accW, z]) (by omega)
      simpa [accW, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
    have hw0 : evalProg 3 (.sndE (.fstE (.var 0))) emptyOracle [accW, z] = some ([], 3) := by
      have u := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
        1) (by omega) 0 emptyOracle [accW, z]) (by omega)
      simpa [accW, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
    rcases evalProg_isPair_of hq0 with ⟨_, _, hisp0⟩
    have hbf0 : (pairWord (fstWord remQ') (sndWord remQ') == remQ') = false :=
      Bool.eq_false_iff.mpr fun ht => by rcases (isPair_iff remQ').mp ht with ⟨_, _, hu⟩; rw [hu'] at hu; cases hu
    have heq0 := evalProg_binary_of (op := .eqWord) (f := 10) hw0
      (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle [accW, z]) (by simp [binOpCost])
    have hi3 := evalProg_ite_of (f := 16) (f' := .const []) heq0
      (by
        simpa [evalBinOp, wordToBool] using evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle [accW, z])
      (by omega)
    have hi2 := evalProg_ite_of (f := 7 * z.length + 50) (t := .const []) hisp0
      (by simpa [wordToBool, hbf0] using hi3) (by omega)
    have hi1 := evalProg_ite_of (f := 7 * z.length + 56) (f' := .const []) hsnd0
      (by simpa [wordToBool] using hi2) (by omega)
    have htot : (z.length + 1) * pbStep.eval z.length + 9 * z.length + 80 ≤ pbClock.eval z.length := by
      have hm := (PolyBound.linear 2).le_mul pbStep z.length
      have ha := ((PolyBound.linear 2).mul pbStep).le_add (PolyBound.linear 20) z.length
      simp only [PolyBound.eval_linear] at hm ha; dsimp only [pbClock]; nlinarith
    have hlet := evalProg_letE_of (f := pbClock.eval z.length) hlb hi1 (by omega)
    dsimp only [L]
    have hrun : ∃ s, evalProg (pbClock.eval z.length) (ttCheckProg pChk2) emptyOracle [z] = some ([true], s) :=
      ⟨_, hlet⟩
    rcases hrun with ⟨_, hrun⟩; rw [hrun]; rfl

/-- Pure helper computing the flattened query list for composed truth-table reductions. -/
private def ttFlatList (qf2 : Word → Word) : List Word → List Word → List Word
  | q :: qs, w :: ws => decodeWordList (qf2 (pairWord q w)) ++ ttFlatList qf2 qs ws
  | _, _ => []

/-- Pure helper computing the intermediate `B`-answer bits for composed truth-table reductions. -/
private def ttEvalBits (qf2 : Word → Word) (ep2 : Lang) : List Word → List Word → Word → Word
  | q :: qs, w :: ws, ansC =>
      let k := (decodeWordList (qf2 (pairWord q w))).length
      ep2 (pairWord (pairWord q w) (ansC.take k)) :: ttEvalBits qf2 ep2 qs ws (ansC.drop k)
  | _, _, _ => []

private theorem ttEvalBits_map (qf2 : Word → Word) (ep2 : Lang) (C : Oracle) :
    ∀ (qs ws : List Word), qs.length = ws.length →
      ttEvalBits qf2 ep2 qs ws ((ttFlatList qf2 qs ws).map C) =
        (qs.zip ws).map (fun p => ep2 (pairWord (pairWord p.1 p.2) ((decodeWordList (qf2
          (pairWord p.1 p.2))).map C))) := by
  intro qs; induction qs with
  | nil => intro ws _; cases ws <;> rfl
  | cons q qs ih =>
      intro ws hlen; cases ws with
      | nil => simp at hlen
      | cons w ws =>
          simp only [ttFlatList, List.map_append, ttEvalBits, List.zip_cons_cons, List.map_cons]
          have hlen1 : ((decodeWordList (qf2 (pairWord q w))).map C).length =
              (decodeWordList (qf2 (pairWord q w))).length := List.length_map ..
          rw [List.take_left' hlen1, List.drop_left' hlen1, ih ws (by simp at hlen; omega)]

/-- Inner loop-step program prepending elements of `decodeWordList (fst acc)` onto `snd acc`. -/
private def ttPushStep : OracleProg :=
  .ite (isPairProg (.fstE (.var 1)))
    (.pairE (.sndE (.fstE (.var 1))) (.pairE (.fstE (.fstE (.var 1))) (.sndE (.var 1))))
    (.var 1)

private theorem evalLoop_ttPush (xs remQ : Word) (acc : List Word) (env : List Word)
    (hlen : remQ.length ≤ xs.length) :
    let M := remQ.length + (encodeWordList acc).length
    ∃ remQ' s, s ≤ xs.length * (16 * M + 60) ∧
      evalLoop (xs.length * (16 * M + 60)) xs (pairWord remQ (encodeWordList acc))
        ttPushStep emptyOracle env =
        some (pairWord remQ' (encodeWordList ((decodeWordListAux xs.length remQ).reverse ++ acc)), s) := by
  induction xs generalizing remQ acc with
  | nil =>
      have hr0 : remQ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      subst hr0; exact ⟨[], 0, by simp, by simp [evalLoop, decodeWordListAux]⟩
  | cons b bs ih =>
      intro M
      let env1 := [b] :: pairWord remQ (encodeWordList acc) :: env
      have hfst : evalProg 2 (.fstE (.var 1)) emptyOracle env1 = some (remQ, 2) := by
        simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
          (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1) (by omega)
      rcases evalProg_isPair_of hfst with ⟨_, _, hisp⟩
      cases hu : unpairWord remQ with
      | none =>
          have hbf : (pairWord (fstWord remQ) (sndWord remQ) == remQ) = false :=
            Bool.eq_false_iff.mpr fun ht => by
              rcases (isPair_iff remQ).mp ht with ⟨_, _, hu'⟩; rw [hu] at hu'; cases hu'
          have hst := evalProg_ite_of (f := 7 * M + 40)
            (t := .pairE (.sndE (.fstE (.var 1))) (.pairE (.fstE (.fstE (.var 1))) (.sndE (.var 1))))
            hisp (by simpa [wordToBool, hbf, env1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1)
            (by dsimp only [M]; omega)
          have hstay : ∀ ys : Word, ∃ s', s' ≤ ys.length * (7 * M + 44) ∧
              evalLoop (ys.length * (7 * M + 44)) ys (pairWord remQ (encodeWordList acc))
                ttPushStep emptyOracle env = some (pairWord remQ (encodeWordList acc), s') := by
            intro ys; induction ys with
            | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
            | cons c cs ihy =>
                let eY := [c] :: pairWord remQ (encodeWordList acc) :: env
                have hfY : evalProg 2 (.fstE (.var 1)) emptyOracle eY = some (remQ, 2) := by
                  simpa [eY, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
                    (evalProg_var_of (f := 1) (by omega) 1 emptyOracle eY) (by omega)
                rcases evalProg_isPair_of hfY with ⟨_, _, hispY⟩
                have hstY := evalProg_ite_of (f := 7 * M + 40)
                  (t := .pairE (.sndE (.fstE (.var 1))) (.pairE (.fstE (.fstE (.var 1))) (.sndE (.var 1))))
                  hispY (by simpa [wordToBool, hbf, eY] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle eY)
                  (by dsimp only [M]; omega)
                rcases ihy with ⟨sy, _, hsy⟩
                have hresY := evalLoop_cons_of (f := (cs.length + 1) * (7 * M + 44))
                  (by simpa [ttPushStep] using hstY) hsy (by dsimp only [M]; nlinarith)
                exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hresY, hresY⟩
          rcases hstay bs with ⟨s₂, _, he₂⟩
          have hres := evalLoop_cons_of (f := (bs.length + 1) * (16 * M + 60))
            (by simpa [ttPushStep] using hst)
            (evalLoop_mono (f₂ := bs.length * (16 * M + 60)) (by dsimp only [M]; nlinarith) he₂)
            (by dsimp only [M]; nlinarith)
          exact ⟨remQ, _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
            by simpa [List.length_cons, decodeWordListAux, hu] using hres⟩
      | some p =>
          rcases p with ⟨hd, tl⟩
          have hreq : remQ = pairWord hd tl := unpairWord_sound hu
          have hbt : (pairWord (fstWord remQ) (sndWord remQ) == remQ) = true := (isPair_iff remQ).mpr ⟨hd, tl, hu⟩
          have hlen_r : remQ.length = 2 * hd.length + tl.length + 1 := by rw [hreq, pairWord_length]
          have hM_eq : tl.length + (encodeWordList (hd :: acc)).length = M := by
            dsimp only [M]; rw [encodeWordList_cons, pairWord_length, hlen_r]; omega
          have hhd : evalProg 3 (.fstE (.fstE (.var 1))) emptyOracle env1 = some (hd, 3) := by
            simpa [evalUnaryOp, hreq] using evalProg_unary_of (op := .fstW) (f := 3) hfst (by omega)
          have htl : evalProg 3 (.sndE (.fstE (.var 1))) emptyOracle env1 = some (tl, 3) := by
            simpa [evalUnaryOp, hreq] using evalProg_unary_of (op := .sndW) (f := 3) hfst (by omega)
          have haccE : evalProg 2 (.sndE (.var 1)) emptyOracle env1 = some (encodeWordList acc, 2) := by
            simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1) (by omega)
          have hpr1 := evalProg_binary_of (op := .pairW) (f := 2 * M + 10) hhd haccE
            (by simp [binOpCost]; dsimp only [M]; omega)
          have hpr2 := evalProg_binary_of (op := .pairW) (f := 5 * M + 20) htl hpr1
            (by simp [binOpCost, evalBinOp, pairWord_length]; dsimp only [M]; omega)
          have hst := evalProg_ite_of (f := 15 * M + 50) (f' := .var 1) hisp
            (by simpa [wordToBool, hbt] using hpr2) (by dsimp only [M]; omega)
          rcases ih tl (hd :: acc) (by simp at hlen; omega) with ⟨remQ', s₂, _, he₂⟩
          have hres := evalLoop_cons_of (f := (bs.length + 1) * (16 * M + 60))
            (by simpa [ttPushStep, evalBinOp, encodeWordList] using hst)
            (evalLoop_mono (f₂ := bs.length * (16 * M + 60)) (by rw [hM_eq]) he₂)
            (by dsimp only [M]; nlinarith)
          exact ⟨remQ', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
            by simpa [List.length_cons, decodeWordListAux, hu, List.reverse_cons, List.append_assoc] using hres⟩

/-- Oracle-free program reversing an `encodeWordList`-encoded list in `var 0`. -/
def revWordListProg : OracleProg :=
  .sndE (.loopBits (.var 0) (.pairE (.var 0) (.const [])) ttPushStep)

private theorem evalProg_revWordList (ws : List Word) (env : List Word) :
    let L := (encodeWordList ws).length
    ∃ s, s ≤ (L + 1) * (16 * L + 70) ∧
      evalProg ((L + 1) * (16 * L + 70)) revWordListProg emptyOracle (encodeWordList ws :: env) =
        some (encodeWordList ws.reverse, s) := by
  intro L
  have hv0 := evalProg_var_of (f := 1) (by omega) 0 emptyOracle (encodeWordList ws :: env)
  have hinit := evalProg_binary_of (op := .pairW) (f := 2 * L + 8) hv0
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (encodeWordList ws :: env))
    (by simp [binOpCost]; dsimp only [L]; omega)
  rcases evalLoop_ttPush (encodeWordList ws) (encodeWordList ws) [] (encodeWordList ws :: env) (le_refl _)
    with ⟨remQ', sL, _, hL⟩
  have hdec : decodeWordListAux L (encodeWordList ws) = ws := by
    have := decodeWordList_encodeWordList ws; simpa [decodeWordList, L] using this
  have hL' : evalLoop (L * (16 * L + 60)) (encodeWordList ws) (pairWord (encodeWordList ws) [])
      ttPushStep emptyOracle (encodeWordList ws :: env) =
      some (pairWord remQ' (encodeWordList ws.reverse), sL) := by
    have h1 : evalLoop (L * (16 * L + 60)) (encodeWordList ws) (pairWord (encodeWordList ws) [])
        ttPushStep emptyOracle (encodeWordList ws :: env) =
        some (pairWord remQ' (encodeWordList ((decodeWordListAux (encodeWordList ws).length
          (encodeWordList ws)).reverse ++ [])), sL) := by
      simpa [L, encodeWordList] using hL
    have hdec' : decodeWordListAux (encodeWordList ws).length (encodeWordList ws) = ws := hdec
    simpa [hdec'] using h1
  have hlb := evalProg_loopBits_of (f := (L + 1) * (16 * L + 68)) hv0
    (by simpa [evalBinOp] using hinit) hL' (by dsimp only [L]; nlinarith)
  have hres := evalProg_unary_of (op := .sndW) (f := (L + 1) * (16 * L + 70)) hlb (by nlinarith)
  exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [revWordListProg, evalUnaryOp, sndWord_pairWord] using hres⟩

/-- Step program for `ttFlatProg`. -/
private def ttFlatStep (pqf2 : OracleProg) : OracleProg :=
  .ite (isPairProg (.fstE (.fstE (.var 1))))
    (.ite (isPairProg (.sndE (.fstE (.var 1))))
      (.letE (.letE (.pairE (.fstE (.fstE (.fstE (.var 1)))) (.fstE (.sndE (.fstE (.var 1))))) (clampVars 1 pqf2))
        (.pairE (.pairE (.sndE (.fstE (.fstE (.var 2)))) (.sndE (.sndE (.fstE (.var 2)))))
          (.sndE (.loopBits (.var 0) (.pairE (.var 0) (.sndE (.var 2))) ttPushStep))))
      (.var 1))
    (.var 1)

/-- Program flattening all second-stage query lists over `var 0 = pairWord qs1 w2list`. -/
def ttFlatProg (pqf2 : OracleProg) : OracleProg :=
  .letE (.sndE (.loopBits (.var 0) (.pairE (.var 0) (.const [])) (ttFlatStep pqf2)))
    (clampVars 1 revWordListProg)

private theorem decodeWordListAux_rev_len_le : ∀ (k : Nat) (w : Word) (a : List Word),
    (encodeWordList ((decodeWordListAux k w).reverse ++ a)).length ≤
      w.length + (encodeWordList a).length
  | 0, _, _ => by simp [decodeWordListAux]
  | k + 1, w, a => by
      simp only [decodeWordListAux]; cases hu : unpairWord w with
      | none => simp
      | some p =>
          rcases p with ⟨h, t⟩; have hweq := unpairWord_sound hu
          have h1 := decodeWordListAux_rev_len_le k t (h :: a)
          have hlen_w : w.length = 2 * h.length + t.length + 1 := by rw [hweq, pairWord_length]
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          simp only [encodeWordList, pairWord_length] at h1; omega

private theorem evalLoop_ttFlat {pqf2 : OracleProg} {pb2 : PolyBound} {qf2 : Word → Word}
    (hqf2 : ComputesInPoly pqf2 emptyOracle pb2 qf2) (M : Nat) :
    let B2 := pb2.eval (3 * M + 1) + 3 * M + 1
    let T := (M + 1) * B2
    let stepC := (B2 + 1) * (16 * (B2 + T) + 100) + 30 * (M + T) + 200
    ∀ (xs remQ : Word) (ws2 acc : List Word) (env : List Word),
      remQ.length ≤ M → (encodeWordList ws2).length ≤ M → remQ.length ≤ xs.length →
      ws2.length = (decodeWordListAux xs.length remQ).length →
      (encodeWordList acc).length + ws2.length * B2 ≤ T →
      ∃ remQ' s, s ≤ xs.length * stepC ∧
        evalLoop (xs.length * stepC) xs (pairWord (pairWord remQ (encodeWordList ws2)) (encodeWordList acc))
          (ttFlatStep pqf2) emptyOracle env =
          some (pairWord (pairWord remQ' [])
            (encodeWordList ((ttFlatList qf2 (decodeWordListAux xs.length remQ) ws2).reverse ++ acc)), s) := by
  intro B2 T stepC xs
  have hsc : 200 ≤ stepC := by dsimp only [stepC]; omega
  induction xs with
  | nil =>
      intro remQ ws2 acc env _ _ hqx hlen _
      have hr0 : remQ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hqx)
      have hw0 : ws2 = [] := List.eq_nil_of_length_eq_zero (by simpa [decodeWordListAux] using hlen)
      subst hr0; subst hw0; exact ⟨[], 0, by simp, by simp [evalLoop, ttFlatList, decodeWordListAux, encodeWordList]⟩
  | cons b bs ih =>
      intro remQ ws2 acc env hqM hwM hqx hlen haccT
      let env1 := [b] :: pairWord (pairWord remQ (encodeWordList ws2)) (encodeWordList acc) :: env
      have hqE : evalProg 3 (.fstE (.fstE (.var 1))) emptyOracle env1 = some (remQ, 3) := by
        have u := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
          1) (by omega) 1 emptyOracle env1) (by omega)
        simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
      have hwE : evalProg 3 (.sndE (.fstE (.var 1))) emptyOracle env1 = some (encodeWordList ws2, 3) := by
        have u := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
          1) (by omega) 1 emptyOracle env1) (by omega)
        simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
      rcases evalProg_isPair_of hqE with ⟨_, _, hispQ⟩
      rcases evalProg_isPair_of hwE with ⟨_, _, hispW⟩
      cases huQ : unpairWord remQ with
      | none =>
          have hw0 : ws2 = [] := List.eq_nil_of_length_eq_zero (by simpa [decodeWordListAux, huQ] using hlen)
          subst hw0
          have hbfQ : (pairWord (fstWord remQ) (sndWord remQ) == remQ) = false :=
            Bool.eq_false_iff.mpr fun ht => by rcases (isPair_iff remQ).mp ht with ⟨_, _, hu⟩; rw [huQ] at hu; cases hu
          have hstay : ∀ ys : Word, ∃ s', s' ≤ ys.length * (7 * M + 45) ∧
              evalLoop (ys.length * (7 * M + 45)) ys (pairWord (pairWord remQ []) (encodeWordList acc))
                (ttFlatStep pqf2) emptyOracle env = some (pairWord (pairWord remQ []) (encodeWordList acc), s') := by
            intro ys; induction ys with
            | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
            | cons c cs ihy =>
                let eY := [c] :: pairWord (pairWord remQ []) (encodeWordList acc) :: env
                have hqY : evalProg 3 (.fstE (.fstE (.var 1))) emptyOracle eY = some (remQ, 3) := by
                  have u := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                    1) (by omega) 1 emptyOracle eY) (by omega)
                  simpa [eY, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
                rcases evalProg_isPair_of hqY with ⟨_, _, hispQY⟩
                have hstY := evalProg_ite_of (f := 7 * M + 42)
                  (t := .ite (isPairProg (.sndE (.fstE (.var 1))))
                    (.letE (.letE (.pairE (.fstE (.fstE (.fstE (.var 1)))) (.fstE (.sndE (.fstE (.var 1)))))
                      (clampVars 1 pqf2))
                      (.pairE (.pairE (.sndE (.fstE (.fstE (.var 2)))) (.sndE (.sndE (.fstE (.var 2)))))
                        (.sndE (.loopBits (.var 0) (.pairE (.var 0) (.sndE (.var 2))) ttPushStep)))) (.var 1))
                  hispQY (by
                    simpa [wordToBool, hbfQ, eY] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle eY)
                  (by omega)
                rcases ihy with ⟨sy, _, hsy⟩
                have hresY := evalLoop_cons_of (f := (cs.length + 1) * (7 * M + 45))
                  (by simpa [ttFlatStep] using hstY) hsy (by nlinarith)
                exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hresY, hresY⟩
          rcases hstay (b :: bs) with ⟨s', _, hs'⟩
          have hres : evalLoop ((b :: bs).length * stepC) (b :: bs) (pairWord (pairWord remQ []) (encodeWordList acc))
              (ttFlatStep pqf2) emptyOracle env = some (pairWord (pairWord remQ []) (encodeWordList acc), s') :=
            evalLoop_mono (Nat.mul_le_mul_left _ (by dsimp only [stepC]; omega)) hs'
          exact ⟨remQ, _, evalLoop_steps_le_fuel hres, by simpa [decodeWordListAux, huQ, ttFlatList, encodeWordList]
            using hres⟩
      | some pQ =>
          rcases pQ with ⟨qHd, qTl⟩
          have hq_eq : remQ = pairWord qHd qTl := unpairWord_sound huQ
          have hqTl_lt : qTl.length < remQ.length := sndWord_length_lt_of_unpair huQ
          have hqHd_lt : qHd.length < remQ.length := by rw [hq_eq, pairWord_length]; omega
          have hbtQ : (pairWord (fstWord remQ) (sndWord remQ) == remQ) = true := (isPair_iff remQ).mpr ⟨qHd, qTl, huQ⟩
          cases ws2 with
          | nil => simp [decodeWordListAux, huQ] at hlen
          | cons wHd ws2' =>
              have hwTl_le : (encodeWordList ws2').length ≤ M := by
                simp only [encodeWordList, pairWord_length] at hwM; omega
              have hwHd_lt : wHd.length < (encodeWordList (wHd :: ws2')).length := by
                simp only [encodeWordList, pairWord_length]; omega
              have hbtW : (pairWord (fstWord (encodeWordList (wHd :: ws2'))) (sndWord (encodeWordList (wHd :: ws2'))) ==
                  encodeWordList (wHd :: ws2')) = true := by simp [encodeWordList]
              have hqHdE : evalProg 4 (.fstE (.fstE (.fstE (.var 1)))) emptyOracle env1 = some (qHd, 4) := by
                simpa [evalUnaryOp, hq_eq] using evalProg_unary_of (op := .fstW) (f := 4) hqE (by omega)
              have hwHdE : evalProg 4 (.fstE (.sndE (.fstE (.var 1)))) emptyOracle env1 = some (wHd, 4) := by
                simpa [evalUnaryOp, encodeWordList] using evalProg_unary_of (op := .fstW) (f := 4) hwE (by omega)
              have hprQW := evalProg_binary_of (op := .pairW) (f := 3 * M + 14) hqHdE hwHdE (by simp [binOpCost]; omega)
              simp only [evalBinOp] at hprQW
              let q2 := qf2 (pairWord qHd wHd)
              rcases hqf2 (pairWord qHd wHd) with ⟨sq2, hq2⟩
              have hq2_len : q2.length ≤ B2 := by
                have h1' := evalProg_length_le hq2; have h2' := (evalProg_steps_le_fuel hq2).2
                have h3' : (pairWord qHd wHd).length ≤ 3 * M + 1 := by rw [pairWord_length]; omega
                have h4' := pb2.eval_mono h3'
                simp only [maxEnv] at h1'; dsimp only [q2, B2]; omega
              have hpb2_le : pb2.eval (pairWord qHd wHd).length ≤ B2 := by
                have h3' : (pairWord qHd wHd).length ≤ 3 * M + 1 := by rw [pairWord_length]; omega
                have h4' := pb2.eval_mono h3'; dsimp only [B2]; omega
              have hletQ2 := evalProg_letE_of (f := B2 + 3 * M + 18) hprQW
                (by rw [evalProg_clamp1_cons]; exact evalProg_mono hpb2_le hq2) (by omega)
              let env2 := q2 :: env1
              have haccLen : (encodeWordList acc).length ≤ T := by simp at haccT; omega
              have hv0 := evalProg_var_of (f := 1) (by omega) 0 emptyOracle env2
              have haccE : evalProg 2 (.sndE (.var 2)) emptyOracle env2 = some (encodeWordList acc, 2) := by
                simpa [env2, env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 2 emptyOracle env2) (by omega)
              have hinit := evalProg_binary_of (op := .pairW) (f := 2 * B2 + T + 10) hv0 haccE
                (by simp [binOpCost, env2]; omega)
              rcases evalLoop_ttPush q2 q2 acc env2 (le_refl _) with ⟨_, sP, _, hP⟩
              have hP' : evalLoop (q2.length * (16 * (B2 + T) + 60)) q2 (pairWord q2 (encodeWordList acc))
                  ttPushStep emptyOracle env2 =
                  some (pairWord _ (encodeWordList ((decodeWordList q2).reverse ++ acc)), sP) :=
                evalLoop_mono (by nlinarith) hP
              have hlb := evalProg_loopBits_of (f := (B2 + 1) * (16 * (B2 + T) + 66) + T + 20) hv0
                (by simpa [evalBinOp, env2] using hinit) hP' (by nlinarith)
              have hrev' := evalProg_unary_of (op := .sndW) (f :=
                (B2 + 1) * (16 * (B2 + T) + 66) + T + 24) hlb (by omega)
              have hrev_len : (encodeWordList ((decodeWordList q2).reverse ++ acc)).length ≤ T := by
                have hsum : (encodeWordList ((decodeWordList q2).reverse ++ acc)).length ≤
                    q2.length + (encodeWordList acc).length := decodeWordListAux_rev_len_le q2.length q2 acc
                simp only [List.length_cons] at haccT; nlinarith
              have hqTl2 : evalProg 4 (.sndE (.fstE (.fstE (.var 2)))) emptyOracle env2 = some (qTl, 4) := by
                have u1 := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                  1) (by omega) 2 emptyOracle env2) (by omega)
                have u2 := evalProg_unary_of (op := .fstW) (f := 3) u1 (by omega)
                simpa [env2, env1, evalUnaryOp, hq_eq] using evalProg_unary_of (op := .sndW) (f := 4) u2 (by omega)
              have hwTl2 : evalProg 4 (.sndE (.sndE (.fstE (.var 2)))) emptyOracle env2 =
                some (encodeWordList ws2', 4) := by
                have u1 := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                  1) (by omega) 2 emptyOracle env2) (by omega)
                have u2 := evalProg_unary_of (op := .sndW) (f := 3) u1 (by omega)
                simpa [env2, env1, evalUnaryOp, encodeWordList] using evalProg_unary_of (op := .sndW) (f :=
                  4) u2 (by omega)
              have hprQW2 := evalProg_binary_of (op := .pairW) (f :=
                3 * M + 14) hqTl2 hwTl2 (by simp [binOpCost]; omega)
              have hprOut := evalProg_binary_of (op := .pairW)
                (f := (B2 + 1) * (16 * (B2 + T) + 66) + 9 * M + 3 * T + 50)
                (by simpa [evalBinOp] using hprQW2) (by simpa [evalUnaryOp] using hrev')
                (by simp [binOpCost, pairWord_length]; omega)
              have hletOut := evalProg_letE_of (f := (B2 + 1) * (16 * (B2 + T) + 68) + 12 * M + 3 * T + 72)
                hletQ2 (by simpa [evalBinOp] using hprOut) (by nlinarith)
              have hiW := evalProg_ite_of (f := (B2 + 1) * (16 * (B2 + T) + 68) + 19 * M + 3 * T + 106)
                (f' := .var 1) hispW (by simp only [wordToBool, hbtW, ↓reduceIte]; exact hletOut) (by omega)
              have hst := evalProg_ite_of (f := (B2 + 1) * (16 * (B2 + T) + 68) + 26 * M + 3 * T + 140)
                (f' := .var 1) hispQ (by simp only [wordToBool, hbtQ, ↓reduceIte]; exact hiW) (by omega)
              have haccT' : (encodeWordList ((decodeWordList q2).reverse ++ acc)).length + ws2'.length * B2 ≤ T := by
                have hsum : (encodeWordList ((decodeWordList q2).reverse ++ acc)).length ≤
                    q2.length + (encodeWordList acc).length := decodeWordListAux_rev_len_le q2.length q2 acc
                simp only [List.length_cons] at haccT; nlinarith
              rcases ih qTl ws2' ((decodeWordList q2).reverse ++ acc) env (by omega) hwTl_le
                (by simp at hqx; omega) (by simp [decodeWordListAux, huQ] at hlen; exact hlen) haccT'
                with ⟨remQ', s₂, _, he₂⟩
              have hst_le : (B2 + 1) * (16 * (B2 + T) + 68) + 26 * M + 3 * T + 140 + 1 ≤ stepC := by
                have hm : (B2 + 1) * (16 * (B2 + T) + 68) ≤ (B2 + 1) * (16 * (B2 + T) + 100) :=
                  Nat.mul_le_mul_left _ (by omega)
                dsimp only [stepC]; omega
              have hres := evalLoop_cons_of (f := (bs.length + 1) * stepC)
                (by simpa [ttFlatStep] using hst) he₂ (add_step_le hst_le)
              exact ⟨remQ', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                by simpa [List.length_cons, decodeWordListAux, huQ, ttFlatList, List.reverse_append,
                  List.append_assoc] using hres⟩

private theorem ttFlat_clock_bound (pb2 : PolyBound) (M : Nat) :
    let C0 := 2 * pb2.c * 3 ^ pb2.d + 4
    let D0 := pb2.d + 1
    let B2 := pb2.eval (3 * M + 1) + 3 * M + 1
    let T := (M + 1) * B2
    let stepC := (B2 + 1) * (16 * (B2 + T) + 100) + 30 * (M + T) + 200
    (2 * M + 12 + M * stepC + 4) + (T + 1) * (16 * T + 70) + 4 ≤
      (PolyBound.mk (80 * C0 * C0 + 700 * C0 + 700) (2 * D0 + 2)).eval M := by
  intro C0 D0 B2 T stepC
  have hp1 : 1 ≤ (M + 1) ^ pb2.d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hp3 : 1 ≤ 3 ^ pb2.d := Nat.one_le_pow _ _ (by omega)
  have hpD : 1 ≤ (M + 1) ^ D0 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hpow3 : (3 * M + 2) ^ pb2.d ≤ 3 ^ pb2.d * (M + 1) ^ pb2.d := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
  have hB2 : B2 ≤ C0 * (M + 1) ^ D0 := by
    have h1 : pb2.eval (3 * M + 1) ≤ 2 * pb2.c * 3 ^ pb2.d * (M + 1) ^ pb2.d := by
      simp only [PolyBound.eval]; rw [show 3 * M + 1 + 1 = 3 * M + 2 by omega]
      have ha : pb2.c * (3 * M + 2) ^ pb2.d ≤ pb2.c * (3 ^ pb2.d * (M + 1) ^ pb2.d) :=
        Nat.mul_le_mul_left _ hpow3
      have hb : pb2.c ≤ pb2.c * (3 ^ pb2.d * (M + 1) ^ pb2.d) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
      nlinarith
    have h2 : (M + 1) ^ pb2.d ≤ (M + 1) ^ D0 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h3 : M + 1 ≤ (M + 1) ^ D0 := by
      have := Nat.pow_le_pow_right (Nat.succ_pos M) (show 1 ≤ D0 by omega)
      simpa using this
    dsimp only [B2, C0]; nlinarith
  have hT : T ≤ C0 * (M + 1) ^ (D0 + 1) := by
    dsimp only [T]; rw [Nat.pow_succ]; nlinarith
  have hC0 : 4 ≤ C0 := by dsimp only [C0]; omega
  have hP := (M + 1) ^ D0
  have hP1 : (M + 1) ^ (D0 + 1) = (M + 1) ^ D0 * (M + 1) := Nat.pow_succ _ _
  have hP2 : (M + 1) ^ (2 * D0 + 2) = (M + 1) ^ (D0 + 1) * (M + 1) ^ (D0 + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hMle : M + 1 ≤ (M + 1) ^ (D0 + 1) := by
    have := Nat.pow_le_pow_right (Nat.succ_pos M) (show 1 ≤ D0 + 1 by omega); simpa using this
  have hDle : (M + 1) ^ D0 ≤ (M + 1) ^ (D0 + 1) :=
    Nat.pow_le_pow_right (Nat.succ_pos M) (by omega)
  have hB2' : B2 ≤ C0 * (M + 1) ^ (D0 + 1) := le_trans hB2 (Nat.mul_le_mul_left _ hDle)
  have hQ1 : 1 ≤ (M + 1) ^ (D0 + 1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hQ2 : (M + 1) ^ (D0 + 1) ≤ (M + 1) ^ (2 * D0 + 2) := by
    rw [hP2]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hB2M : M * ((B2 + 1) * (16 * (B2 + T) + 100)) ≤
      (32 * C0 * C0 + 200 * C0 + 200) * (M + 1) ^ (2 * D0 + 2) := by
    have hmul : (M + 1) * (B2 + 1) ≤ (C0 + 1) * (M + 1) ^ (D0 + 1) := by
      rw [hP1]; nlinarith
    have hmul2 : 16 * (B2 + T) + 100 ≤ (32 * C0 + 100) * (M + 1) ^ (D0 + 1) := by nlinarith
    have hstep1 : M * ((B2 + 1) * (16 * (B2 + T) + 100)) ≤
        ((M + 1) * (B2 + 1)) * (16 * (B2 + T) + 100) := by nlinarith
    have hstep2 : ((M + 1) * (B2 + 1)) * (16 * (B2 + T) + 100) ≤
        ((C0 + 1) * (M + 1) ^ (D0 + 1)) * ((32 * C0 + 100) * (M + 1) ^ (D0 + 1)) :=
      Nat.mul_le_mul hmul hmul2
    have hstep3 : ((C0 + 1) * (M + 1) ^ (D0 + 1)) * ((32 * C0 + 100) * (M + 1) ^ (D0 + 1)) =
        ((C0 + 1) * (32 * C0 + 100)) * (M + 1) ^ (2 * D0 + 2) := by rw [hP2]; ring
    nlinarith
  have hrev : (T + 1) * (16 * T + 70) ≤
      (16 * C0 * C0 + 100 * C0 + 100) * (M + 1) ^ (2 * D0 + 2) := by
    have h1 : T + 1 ≤ (C0 + 1) * (M + 1) ^ (D0 + 1) := by nlinarith
    have h2 : 16 * T + 70 ≤ (16 * C0 + 70) * (M + 1) ^ (D0 + 1) := by nlinarith
    have h3 := Nat.mul_le_mul h1 h2
    have h4 : ((C0 + 1) * (M + 1) ^ (D0 + 1)) * ((16 * C0 + 70) * (M + 1) ^ (D0 + 1)) =
        ((C0 + 1) * (16 * C0 + 70)) * (M + 1) ^ (2 * D0 + 2) := by rw [hP2]; ring
    nlinarith
  have hlin : M * (30 * (M + T) + 200) ≤ (30 * C0 + 260) * (M + 1) ^ (2 * D0 + 2) := by
    have h1 : 30 * (M + T) + 200 ≤ (30 * C0 + 230) * (M + 1) ^ (D0 + 1) := by nlinarith
    have h2 : M * (30 * (M + T) + 200) ≤ (M + 1) ^ (D0 + 1) * ((30 * C0 + 230) * (M + 1) ^ (D0 + 1)) :=
      Nat.mul_le_mul (by omega) h1
    have h3 : (M + 1) ^ (D0 + 1) * ((30 * C0 + 230) * (M + 1) ^ (D0 + 1)) =
        (30 * C0 + 230) * (M + 1) ^ (2 * D0 + 2) := by rw [hP2]; ring
    nlinarith
  simp only [PolyBound.eval]
  have hsc_split : M * stepC = M * ((B2 + 1) * (16 * (B2 + T) + 100)) + M * (30 * (M + T) + 200) := by
    dsimp only [stepC]; ring
  nlinarith

private theorem ttFlat_polyFn {pqf2 : OracleProg} {pb2 : PolyBound} {qf2 : Word → Word}
    (hqf2 : ComputesInPoly pqf2 emptyOracle pb2 qf2) :
    ∃ (flatFn : Word → Word), PolyFn flatFn ∧
      ∀ qs1 (ws2 : List Word), ws2.length = (decodeWordList qs1).length →
        flatFn (pairWord qs1 (encodeWordList ws2)) =
          encodeWordList (ttFlatList qf2 (decodeWordList qs1) ws2) := by
  let C0 : Nat := 2 * pb2.c * 3 ^ pb2.d + 4
  let D0 : Nat := pb2.d + 1
  let pbClock : PolyBound := PolyBound.mk (80 * C0 * C0 + 700 * C0 + 700) (2 * D0 + 2)
  let flatFn : Word → Word := fun z =>
    match evalProg (pbClock.eval z.length) (ttFlatProg pqf2) emptyOracle [z] with
    | some (res, _) => res | none => []
  refine ⟨flatFn, simClock_polyFn (ttFlatProg pqf2) pbClock, fun qs1 ws2 hlen => ?_⟩
  let z := pairWord qs1 (encodeWordList ws2)
  have hqM : qs1.length ≤ z.length := by simp [z, pairWord_length]; omega
  have hwM : (encodeWordList ws2).length ≤ z.length := by simp [z, pairWord_length]; omega
  have hdec : decodeWordListAux z.length qs1 = decodeWordList qs1 :=
    decodeWordListAux_eq_of_le z.length qs1.length qs1 hqM (le_refl _)
  have hwlen : ws2.length ≤ z.length := le_trans (list_length_le_encodeWordList ws2) hwM
  rcases evalLoop_ttFlat hqf2 z.length z qs1 ws2 [] [z] hqM hwM hqM (by rw [hdec]; exact hlen)
    (by simp only [encodeWordList, List.length_nil, Nat.zero_add]; exact Nat.mul_le_mul_right _ (by omega))
    with ⟨remQ', sL, _, hL⟩
  let B2 := pb2.eval (3 * z.length + 1) + 3 * z.length + 1
  let T := (z.length + 1) * B2
  let stepC := (B2 + 1) * (16 * (B2 + T) + 100) + 30 * (z.length + T) + 200
  have hflat_le : (encodeWordList (ttFlatList qf2 (decodeWordList qs1) ws2).reverse).length ≤ T := by
    have hrev_bound : ∀ (qs ws : List Word), qs.length = ws.length →
        (∀ q ∈ qs, q.length ≤ z.length) → (∀ w ∈ ws, w.length ≤ z.length) →
        (encodeWordList (ttFlatList qf2 qs ws).reverse).length ≤ ws.length * B2 := by
      intro qs; induction qs with
      | nil => intro ws _ _ _; cases ws <;> simp [ttFlatList]
      | cons q qs' ihq =>
          intro ws hl hqs hws; cases ws with
          | nil => simp at hl
          | cons w ws' =>
              have hq1 : q.length ≤ z.length := hqs q (List.mem_cons_self ..)
              have hw1 : w.length ≤ z.length := hws w (List.mem_cons_self ..)
              rcases hqf2 (pairWord q w) with ⟨_, hq2⟩
              have hq2l : (qf2 (pairWord q w)).length ≤ B2 := by
                have h1' := evalProg_length_le hq2; have h2' := (evalProg_steps_le_fuel hq2).2
                have h3' : (pairWord q w).length ≤ 3 * z.length + 1 := by rw [pairWord_length]; omega
                have h4' := pb2.eval_mono h3'; simp only [maxEnv] at h1'; dsimp only [B2]; omega
              have hrest := ihq ws' (by simp at hl; omega)
                (fun u hu => hqs u (List.mem_cons_of_mem _ hu)) (fun u hu => hws u (List.mem_cons_of_mem _ hu))
              have h1' : (encodeWordList ((ttFlatList qf2 (q :: qs') (w :: ws')).reverse)).length =
                  (encodeWordList ((ttFlatList qf2 qs' ws').reverse ++
                    (decodeWordList (qf2 (pairWord q w))).reverse)).length := by
                simp [ttFlatList, List.reverse_append]
              have happ : ∀ l1 l2 : List Word, (encodeWordList (l1 ++ l2)).length =
                  (encodeWordList l1).length + (encodeWordList l2).length := by
                intro l1 l2; induction l1 with
                | nil => simp [encodeWordList]
                | cons a as iha => simp only [List.cons_append, encodeWordList, pairWord_length, iha]; omega
              rw [h1', happ]
              have hrev2 := decodeWordListAux_rev_len_le (qf2 (pairWord q w)).length (qf2 (pairWord q w)) []
              simp only [List.append_nil, encodeWordList, List.length_nil, Nat.add_zero] at hrev2
              change (encodeWordList (decodeWordList (qf2 (pairWord q w))).reverse).length ≤
                (qf2 (pairWord q w)).length at hrev2
              simp only [List.length_cons]; nlinarith
    have hqs_mem : ∀ q ∈ decodeWordList qs1, q.length ≤ z.length := by
      have hsub : ∀ (k : Nat) (u : Word), ∀ q ∈ decodeWordListAux k u, q.length ≤ u.length := by
        intro k; induction k with
        | zero => intro u q hq; simp [decodeWordListAux] at hq
        | succ k ihk =>
            intro u q hq; simp only [decodeWordListAux] at hq; cases hu : unpairWord u with
            | none => rw [hu] at hq; cases hq
            | some p =>
                rcases p with ⟨h, t⟩; rw [hu] at hq; have hueq := unpairWord_sound hu
                have hlen_u : u.length = 2 * h.length + t.length + 1 := by rw [hueq, pairWord_length]
                rcases List.mem_cons.mp hq with rfl | hr
                · omega
                · have := ihk t q hr; omega
      intro q hq; exact le_trans (hsub qs1.length qs1 q hq) hqM
    have hws_mem : ∀ w ∈ ws2, w.length ≤ z.length := by
      have hsub : ∀ (ws : List Word), ∀ w ∈ ws, w.length ≤ (encodeWordList ws).length := by
        intro ws; induction ws with
        | nil => intro w hw; cases hw
        | cons a as iha =>
            intro w hw; simp only [encodeWordList, pairWord_length]
            rcases List.mem_cons.mp hw with rfl | hr
            · omega
            · have := iha w hr; omega
      intro w hw; exact le_trans (hsub ws2 w hw) hwM
    exact le_trans (hrev_bound (decodeWordList qs1) ws2 hlen.symm hqs_mem hws_mem)
      (Nat.mul_le_mul_right _ (by omega))
  have hv0 := evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]
  have hinit := evalProg_binary_of (op := .pairW) (f := 2 * z.length + 8) hv0
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle [z])
    (by simp [binOpCost]; omega)
  have hL' : evalLoop (z.length * stepC) z (pairWord z []) (ttFlatStep pqf2) emptyOracle [z] =
      some (pairWord (pairWord remQ' []) (encodeWordList (ttFlatList qf2 (decodeWordList qs1) ws2).reverse), sL) := by
    have h1 := hL
    rw [hdec, List.append_nil] at h1
    exact h1
  have hlb := evalProg_loopBits_of (f := 2 * z.length + 12 + z.length * stepC) hv0
    (by simpa [evalBinOp] using hinit) hL' (by omega)
  have hsnd := evalProg_unary_of (op := .sndW) (f := 2 * z.length + 12 + z.length * stepC + 2)
    hlb (by omega)
  simp only [evalUnaryOp, sndWord_pairWord] at hsnd
  let revWs := (ttFlatList qf2 (decodeWordList qs1) ws2).reverse
  have hrev_len : (encodeWordList revWs).length ≤ T := hflat_le
  rcases evalProg_revWordList revWs [] with ⟨sR0, _, hR0⟩
  have hR' : evalProg ((T + 1) * (16 * T + 70)) (clampVars 1 revWordListProg) emptyOracle
      (encodeWordList revWs :: [z]) = some (encodeWordList revWs.reverse, sR0) := by
    have hc1 := evalProg_env_append (((encodeWordList revWs).length + 1) * (16 * (encodeWordList revWs).length + 70))
      1 (clampVars 1 revWordListProg) emptyOracle [encodeWordList revWs] [z] (clampVars_maxVar 1 _) rfl
    have hc2 := evalProg_clampVars (((encodeWordList revWs).length + 1) * (16 * (encodeWordList revWs).length + 70))
      1 revWordListProg emptyOracle [encodeWordList revWs] (by simp)
    rw [List.singleton_append] at hc1
    have hfuel_le : ((encodeWordList revWs).length + 1) * (16 * (encodeWordList revWs).length + 70) ≤
        (T + 1) * (16 * T + 70) := Nat.mul_le_mul (by omega) (by omega)
    exact evalProg_mono hfuel_le (by rw [hc1, hc2]; exact hR0)
  have hclk := ttFlat_clock_bound pb2 z.length
  have hclk_le : (2 * z.length + 12 + z.length * stepC + 2) + (T + 1) * (16 * T + 70) + 1 ≤
      pbClock.eval z.length := by
    refine le_trans ?_ hclk
    dsimp only [stepC, T, B2]; omega
  have hlet := evalProg_letE_of (f := pbClock.eval z.length) hsnd hR' hclk_le
  dsimp only [flatFn]; rw [ttFlatProg, hlet]
  simp only [revWs, List.reverse_reverse]

/-! ### Answer-Bit Slicing and Second-Stage Truth-Table Evaluation -/

/-- Step program peeling one answer bit per element of an encoded query list `remQ2`.
Accumulator has shape `pairWord (pairWord remQ2 taken) remAns`. -/
private def peelAnsStep : OracleProg :=
  .ite (isPairProg (.fstE (.fstE (.var 1))))
    (.pairE
      (.pairE (.sndE (.fstE (.fstE (.var 1))))
        (.appendE (.sndE (.fstE (.var 1))) (.ite (.sndE (.var 1)) (.const [true]) (.const [false]))))
      (.unary .tailW (.sndE (.var 1))))
    (.var 1)

private theorem evalLoop_peelAns (xs remQ2 taken remAns : Word) (env : List Word)
    (hqx : remQ2.length ≤ xs.length) :
    let L := remQ2.length + taken.length + remAns.length + xs.length
    let qs := decodeWordListAux xs.length remQ2
    qs.length ≤ remAns.length →
    ∃ remQ2' s, s ≤ xs.length * (16 * L + 80) ∧
      evalLoop (xs.length * (16 * L + 80)) xs (pairWord (pairWord remQ2 taken) remAns)
        peelAnsStep emptyOracle env =
        some (pairWord (pairWord remQ2' (taken ++ remAns.take qs.length)) (remAns.drop qs.length), s) := by
  induction xs generalizing remQ2 taken remAns with
  | nil =>
      intro L qs _
      have hr0 : remQ2 = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hqx)
      subst hr0; exact ⟨[], 0, by simp, by simp [evalLoop, qs, decodeWordListAux]⟩
  | cons b bs ih =>
      intro L qs hlen
      let env1 := [b] :: pairWord (pairWord remQ2 taken) remAns :: env
      have hqE : evalProg 3 (.fstE (.fstE (.var 1))) emptyOracle env1 = some (remQ2, 3) := by
        have u := evalProg_unary_of (op := .fstW) (f := 2)
          (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1) (by omega)
        simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
      rcases evalProg_isPair_of hqE with ⟨_, _, hisp⟩
      cases hu : unpairWord remQ2 with
      | none =>
          have hbf : (pairWord (fstWord remQ2) (sndWord remQ2) == remQ2) = false :=
            Bool.eq_false_iff.mpr fun ht => by
              rcases (isPair_iff remQ2).mp ht with ⟨_, _, hu'⟩; rw [hu] at hu'; cases hu'
          have hst := evalProg_ite_of (f := 7 * remQ2.length + 40)
            (t := .pairE
              (.pairE (.sndE (.fstE (.fstE (.var 1))))
                (.appendE (.sndE (.fstE (.var 1))) (.ite (.sndE (.var 1)) (.const [true]) (.const [false]))))
              (.unary .tailW (.sndE (.var 1))))
            hisp (by simpa [wordToBool, hbf, env1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1)
            (by omega)
          have hstay : ∀ ys : Word, ∃ s', s' ≤ ys.length * (7 * remQ2.length + 44) ∧
              evalLoop (ys.length * (7 * remQ2.length + 44)) ys (pairWord (pairWord remQ2 taken) remAns)
                peelAnsStep emptyOracle env = some (pairWord (pairWord remQ2 taken) remAns, s') := by
            intro ys; induction ys with
            | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
            | cons c cs ihy =>
                let eY := [c] :: pairWord (pairWord remQ2 taken) remAns :: env
                have hqY : evalProg 3 (.fstE (.fstE (.var 1))) emptyOracle eY = some (remQ2, 3) := by
                  have u := evalProg_unary_of (op := .fstW) (f := 2)
                    (evalProg_var_of (f := 1) (by omega) 1 emptyOracle eY) (by omega)
                  simpa [eY, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
                rcases evalProg_isPair_of hqY with ⟨_, _, hispY⟩
                have hstY := evalProg_ite_of (f := 7 * remQ2.length + 40)
                  (t := .pairE
                    (.pairE (.sndE (.fstE (.fstE (.var 1))))
                      (.appendE (.sndE (.fstE (.var 1))) (.ite (.sndE (.var 1)) (.const [true]) (.const [false]))))
                    (.unary .tailW (.sndE (.var 1))))
                  hispY (by simpa [wordToBool, hbf, eY] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle eY)
                  (by omega)
                rcases ihy with ⟨sy, _, hsy⟩
                have hrY := evalLoop_cons_of (f := (cs.length + 1) * (7 * remQ2.length + 44))
                  (by simpa [peelAnsStep] using hstY) hsy (by nlinarith)
                exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hrY, hrY⟩
          rcases hstay (b :: bs) with ⟨s', _, hs'⟩
          have hres := evalLoop_mono (f₂ := (b :: bs).length * (16 * L + 80))
            (by dsimp only [L]; nlinarith) hs'
          exact ⟨remQ2, _, evalLoop_steps_le_fuel hres,
            by simpa [qs, decodeWordListAux, hu] using hres⟩
      | some p =>
          rcases p with ⟨qHd, qTl⟩
          have hqeq := unpairWord_sound hu
          have hqTl_lt := sndWord_length_lt_of_unpair hu
          have hbt : (pairWord (fstWord remQ2) (sndWord remQ2) == remQ2) = true :=
            (isPair_iff remQ2).mpr ⟨qHd, qTl, hu⟩
          cases remAns with
          | nil => simp [qs, decodeWordListAux, hu] at hlen
          | cons bit ansTl =>
              have hqTlE : evalProg 4 (.sndE (.fstE (.fstE (.var 1)))) emptyOracle env1 = some (qTl, 4) := by
                simpa [evalUnaryOp, hqeq] using evalProg_unary_of (op := .sndW) (f := 4) hqE (by omega)
              have htkE : evalProg 3 (.sndE (.fstE (.var 1))) emptyOracle env1 = some (taken, 3) := by
                have u := evalProg_unary_of (op := .fstW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1) (by omega)
                simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
              have hansE : evalProg 2 (.sndE (.var 1)) emptyOracle env1 = some (bit :: ansTl, 2) := by
                simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1) (by omega)
              have hbitE : evalProg 6 (.ite (.sndE (.var 1)) (.const [true]) (.const [false]))
                  emptyOracle env1 = some ([bit], 5) := by
                cases bit
                · simpa [wordToBool] using evalProg_ite_of (f := 6) (t := .const [true]) hansE
                    (evalProg_const_of (w := [false]) (f := 2) (by simp) emptyOracle env1) (by omega)
                · simpa [wordToBool] using evalProg_ite_of (f := 6) (f' := .const [false]) hansE
                    (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle env1) (by omega)
              have happ := evalProg_binary_of (op := .appendW) (f := taken.length + 14) htkE hbitE
                (by simp [binOpCost]; omega)
              have hpr1 := evalProg_binary_of (op := .pairW) (f := 2 * qTl.length + 2 * taken.length + 26)
                hqTlE happ (by simp [binOpCost, evalBinOp]; omega)
              have htlE : evalProg 3 (.unary .tailW (.sndE (.var 1))) emptyOracle env1 = some (ansTl, 3) := by
                simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 3) hansE (by omega)
              have hpr2 := evalProg_binary_of (op := .pairW)
                (f := 6 * qTl.length + 4 * taken.length + ansTl.length + 42) hpr1 htlE
                (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
              have hst := evalProg_ite_of (f := 16 * L + 78) (f' := .var 1) hisp
                (by simpa [wordToBool, hbt, evalBinOp] using hpr2)
                (by simp only [L, List.length_cons]; omega)
              have hL' : qTl.length + (taken ++ [bit]).length + ansTl.length + bs.length ≤ L := by
                simp only [L, List.length_append, List.length_cons, List.length_nil]; omega
              rcases ih qTl (taken ++ [bit]) ansTl (by simp at hqx; omega)
                (by simp [qs, decodeWordListAux, hu] at hlen; omega) with ⟨remQ2', s₂, _, he₂⟩
              have he₂' := evalLoop_mono (f₂ := bs.length * (16 * L + 80))
                (Nat.mul_le_mul_left _ (by omega)) he₂
              have hres := evalLoop_cons_of (f := (bs.length + 1) * (16 * L + 80))
                (by simpa [peelAnsStep] using hst) he₂' (by nlinarith)
              exact ⟨remQ2', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                by simpa [List.length_cons, qs, decodeWordListAux, hu, List.append_assoc] using hres⟩

/-- Step program for `ttEvalProg`: evaluates each second-stage truth-table on its peeled answer slice.
Accumulator has shape `pairWord (pairWord remQ remW) (pairWord remAns accBits)`. -/
private def ttEvalStep (pqf2 pep2 : OracleProg) : OracleProg :=
  .ite (isPairProg (.fstE (.fstE (.var 1))))
    (.ite (isPairProg (.sndE (.fstE (.var 1))))
      (.letE (.pairE (.fstE (.fstE (.fstE (.var 1)))) (.fstE (.sndE (.fstE (.var 1)))))
        (.letE (clampVars 1 pqf2)
          (.letE (.loopBits (.var 0) (.pairE (.pairE (.var 0) (.const [])) (.fstE (.sndE (.var 3)))) peelAnsStep)
            (.letE (.letE (.pairE (.var 2) (.sndE (.fstE (.var 0)))) (clampVars 1 pep2))
              (.pairE
                (.pairE (.sndE (.fstE (.fstE (.var 5)))) (.sndE (.sndE (.fstE (.var 5)))))
                (.pairE (.sndE (.var 1))
                  (.appendE (.sndE (.sndE (.var 5)))
                    (.ite (.var 0) (.const [true]) (.const [false])))))))))
      (.var 1))
    (.var 1)

/-- Program computing `ttEvalBits qf2 ep2 qs1 ws2 ansAll` from
`var 0 = pairWord (pairWord qs1 (encodeWordList ws2)) ansAll`. -/
private def ttEvalProg (pqf2 pep2 : OracleProg) : OracleProg :=
  .sndE (.sndE (.loopBits (.fstE (.fstE (.var 0)))
    (.pairE (.fstE (.var 0)) (.pairE (.sndE (.var 0)) (.const [])))
    (ttEvalStep pqf2 pep2)))

private theorem ttEvalBits_spec {B C : Lang} {vp2 ep2 : Lang} {qf2 : Word → Word} {pb2 : PolyBound}
    (hcon2 : ∀ x w, w.length ≤ pb2.eval x.length → vp2 (pairWord x w) = true →
      B x = ep2 (pairWord (pairWord x w) ((decodeWordList (qf2 (pairWord x w))).map C))) :
    ∀ (qs ws : List Word) (tail : Word),
      qs.length = ws.length →
      (∀ i (_hi : i < qs.length),
        (ws.getD i []).length ≤ pb2.eval (qs.getD i []).length ∧
        vp2 (pairWord (qs.getD i []) (ws.getD i [])) = true) →
      ttEvalBits qf2 ep2 qs ws ((ttFlatList qf2 qs ws).map C ++ tail) = qs.map B := by
  intro qs; induction qs with
  | nil => intro ws tail hl _; cases ws <;> simp [ttEvalBits]
  | cons q qs' ih =>
      intro ws tail hl hval
      cases ws with
      | nil => simp at hl
      | cons w ws' =>
          have h0 := hval 0 (by simp)
          simp only [List.getD_cons_zero] at h0
          have hrest : ∀ i (_hi : i < qs'.length),
              (ws'.getD i []).length ≤ pb2.eval (qs'.getD i []).length ∧
              vp2 (pairWord (qs'.getD i []) (ws'.getD i [])) = true := fun i hi => by
            simpa using hval (i + 1) (by simp; omega)
          have htake : ((decodeWordList (qf2 (pairWord q w))).map C ++
              ((ttFlatList qf2 qs' ws').map C ++ tail)).take
              (decodeWordList (qf2 (pairWord q w))).length =
              (decodeWordList (qf2 (pairWord q w))).map C := by
            rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          have hdrop : ((decodeWordList (qf2 (pairWord q w))).map C ++
              ((ttFlatList qf2 qs' ws').map C ++ tail)).drop
              (decodeWordList (qf2 (pairWord q w))).length =
              (ttFlatList qf2 qs' ws').map C ++ tail := by
            rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]; simp
          simp only [ttEvalBits, ttFlatList, List.map_append, List.append_assoc, htake, hdrop,
            ← hcon2 q w h0.1 h0.2, ih ws' tail (by simp at hl; omega) hrest, List.map_cons]

private theorem evalLoop_ttEval {pqf2 pep2 : OracleProg} {pb2 pbE2 : PolyBound}
    {qf2 : Word → Word} {ep2 : Lang}
    (hqf2 : ComputesInPoly pqf2 emptyOracle pb2 qf2)
    (hep2 : DecidesInPoly pep2 emptyOracle pbE2 ep2) (M : Nat) :
    let B2 := pb2.eval (3 * M + 1) + 3 * M + 1
    let E2 := pbE2.eval (6 * M + B2 + 4)
    let stepC := B2 * (16 * (2 * B2 + M) + 80) + E2 + 45 * M + 20 * B2 + 220
    ∀ (xs remQ : Word) (ws2 : List Word) (remAns accBits : Word) (env : List Word),
      remQ.length ≤ M → (encodeWordList ws2).length ≤ M → remQ.length ≤ xs.length →
      remAns.length ≤ M → accBits.length + xs.length ≤ M →
      ws2.length = (decodeWordListAux xs.length remQ).length →
      (ttFlatList qf2 (decodeWordListAux xs.length remQ) ws2).length ≤ remAns.length →
      ∃ remQ' remAns' s, s ≤ xs.length * stepC ∧
        evalLoop (xs.length * stepC) xs
          (pairWord (pairWord remQ (encodeWordList ws2)) (pairWord remAns accBits))
          (ttEvalStep pqf2 pep2) emptyOracle env =
          some (pairWord (pairWord remQ' [])
            (pairWord remAns' (accBits ++ ttEvalBits qf2 ep2 (decodeWordListAux xs.length remQ) ws2 remAns)), s) := by
  intro B2 E2 stepC xs
  have hsc : 200 ≤ stepC := by dsimp only [stepC]; omega
  induction xs with
  | nil =>
      intro remQ ws2 remAns accBits env _ _ hqx _ _ hlen _
      have hr0 : remQ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hqx)
      have hw0 : ws2 = [] := List.eq_nil_of_length_eq_zero (by simpa [decodeWordListAux] using hlen)
      subst hr0; subst hw0
      exact ⟨[], remAns, 0, by simp, by simp [evalLoop, ttEvalBits, decodeWordListAux, encodeWordList]⟩
  | cons b bs ih =>
      intro remQ ws2 remAns accBits env hqM hwM hqx haM haccM hlen hflatLen
      let env1 := [b] :: pairWord (pairWord remQ (encodeWordList ws2)) (pairWord remAns accBits) :: env
      have hqE : evalProg 3 (.fstE (.fstE (.var 1))) emptyOracle env1 = some (remQ, 3) := by
        have u := evalProg_unary_of (op := .fstW) (f := 2)
          (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1) (by omega)
        simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
      have hwE : evalProg 3 (.sndE (.fstE (.var 1))) emptyOracle env1 = some (encodeWordList ws2, 3) := by
        have u := evalProg_unary_of (op := .fstW) (f := 2)
          (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1) (by omega)
        simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
      rcases evalProg_isPair_of hqE with ⟨_, _, hispQ⟩
      rcases evalProg_isPair_of hwE with ⟨_, _, hispW⟩
      cases huQ : unpairWord remQ with
      | none =>
          have hw0 : ws2 = [] := List.eq_nil_of_length_eq_zero (by simpa [decodeWordListAux, huQ] using hlen)
          subst hw0
          have hbfQ : (pairWord (fstWord remQ) (sndWord remQ) == remQ) = false :=
            Bool.eq_false_iff.mpr fun ht => by rcases (isPair_iff remQ).mp ht with ⟨_, _, hu⟩; rw [huQ] at hu; cases hu
          have hstay : ∀ ys : Word, ∃ s', s' ≤ ys.length * (7 * M + 45) ∧
              evalLoop (ys.length * (7 * M + 45)) ys
                (pairWord (pairWord remQ []) (pairWord remAns accBits))
                (ttEvalStep pqf2 pep2) emptyOracle env =
                some (pairWord (pairWord remQ []) (pairWord remAns accBits), s') := by
            intro ys; induction ys with
            | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
            | cons c cs ihy =>
                let eY := [c] :: pairWord (pairWord remQ []) (pairWord remAns accBits) :: env
                have hqY : evalProg 3 (.fstE (.fstE (.var 1))) emptyOracle eY = some (remQ, 3) := by
                  have u := evalProg_unary_of (op := .fstW) (f := 2)
                    (evalProg_var_of (f := 1) (by omega) 1 emptyOracle eY) (by omega)
                  simpa [eY, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
                rcases evalProg_isPair_of hqY with ⟨_, _, hispQY⟩
                have hstY := evalProg_ite_of (f := 7 * M + 42)
                  (t := .ite (isPairProg (.sndE (.fstE (.var 1))))
                    (.letE (.pairE (.fstE (.fstE (.fstE (.var 1)))) (.fstE (.sndE (.fstE (.var 1)))))
                      (.letE (clampVars 1 pqf2)
                        (.letE (.loopBits (.var 0) (.pairE (.pairE (.var 0) (.const [])) (.fstE (.sndE
                          (.var 3)))) peelAnsStep)
                          (.letE (.letE (.pairE (.var 2) (.sndE (.fstE (.var 0)))) (clampVars 1 pep2))
                            (.pairE
                              (.pairE (.sndE (.fstE (.fstE (.var 5)))) (.sndE (.sndE (.fstE (.var 5)))))
                              (.pairE (.sndE (.var 1))
                                (.appendE (.sndE (.sndE (.var 5)))
                                  (.ite (.var 0) (.const [true]) (.const [false])))))))))
                    (.var 1))
                  hispQY (by simpa [wordToBool, hbfQ, eY] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle eY)
                  (by omega)
                rcases ihy with ⟨sy, _, hsy⟩
                have hrY := evalLoop_cons_of (f := (cs.length + 1) * (7 * M + 45))
                  (by simpa [ttEvalStep] using hstY) hsy (by nlinarith)
                exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hrY, hrY⟩
          rcases hstay (b :: bs) with ⟨s', _, hs'⟩
          have hres := evalLoop_mono (f₂ := (b :: bs).length * stepC)
            (Nat.mul_le_mul_left _ (by dsimp only [stepC]; omega)) hs'
          exact ⟨remQ, remAns, _, evalLoop_steps_le_fuel hres,
            by simpa [decodeWordListAux, huQ, ttEvalBits, encodeWordList] using hres⟩
      | some pQ =>
          rcases pQ with ⟨qHd, qTl⟩
          have hqeq := unpairWord_sound huQ
          have hqTl_lt := sndWord_length_lt_of_unpair huQ
          have hqHd_lt : qHd.length < remQ.length := by rw [hqeq, pairWord_length]; omega
          have hbtQ : (pairWord (fstWord remQ) (sndWord remQ) == remQ) = true :=
            (isPair_iff remQ).mpr ⟨qHd, qTl, huQ⟩
          cases ws2 with
          | nil => simp [decodeWordListAux, huQ] at hlen
          | cons wHd ws2' =>
              have hwTl_le : (encodeWordList ws2').length ≤ M := by
                simp only [encodeWordList, pairWord_length] at hwM; omega
              have hwHd_lt : wHd.length < (encodeWordList (wHd :: ws2')).length := by
                simp only [encodeWordList, pairWord_length]; omega
              have hbtW : (pairWord (fstWord (encodeWordList (wHd :: ws2')))
                  (sndWord (encodeWordList (wHd :: ws2'))) == encodeWordList (wHd :: ws2')) = true := by
                simp [encodeWordList]
              have hqHdE : evalProg 4 (.fstE (.fstE (.fstE (.var 1)))) emptyOracle env1 = some (qHd, 4) := by
                simpa [evalUnaryOp, hqeq] using evalProg_unary_of (op := .fstW) (f := 4) hqE (by omega)
              have hwHdE : evalProg 4 (.fstE (.sndE (.fstE (.var 1)))) emptyOracle env1 = some (wHd, 4) := by
                simpa [evalUnaryOp, encodeWordList] using evalProg_unary_of (op := .fstW) (f := 4) hwE (by omega)
              have hprQW := evalProg_binary_of (op := .pairW) (f := 3 * M + 14) hqHdE hwHdE
                (by simp [binOpCost]; omega)
              simp only [evalBinOp] at hprQW
              let qw := pairWord qHd wHd
              have hqw_le : qw.length ≤ 3 * M + 1 := by simp only [qw, pairWord_length]; omega
              let env2 := qw :: env1
              rcases hqf2 qw with ⟨sq2, hq2⟩
              have hq2l : (qf2 qw).length ≤ B2 := by
                have h1' := evalProg_length_le hq2; have h2' := (evalProg_steps_le_fuel hq2).2
                have h3' := pb2.eval_mono hqw_le; simp only [maxEnv] at h1'; dsimp only [B2]; omega
              have hq2E : evalProg B2 (clampVars 1 pqf2) emptyOracle env2 = some (qf2 qw, sq2) := by
                have hc1 := evalProg_env_append (pb2.eval qw.length) 1 (clampVars 1 pqf2)
                  emptyOracle [qw] env1 (clampVars_maxVar 1 pqf2) rfl
                have hc2 := evalProg_clampVars (pb2.eval qw.length) 1 pqf2 emptyOracle [qw] (by simp)
                rw [List.singleton_append] at hc1
                exact evalProg_mono (f₁ := pb2.eval qw.length)
                  (by dsimp only [B2]; have := pb2.eval_mono hqw_le; omega)
                  (by dsimp only [env2]; rw [hc1, hc2]; exact hq2)
              let q2 := qf2 qw
              have hq2l' : q2.length ≤ B2 := hq2l
              let k := (decodeWordList q2).length
              have hk_le : k ≤ q2.length := decodeWordList_length_le q2
              have hflat_split : k + (ttFlatList qf2 (decodeWordListAux bs.length qTl) ws2').length ≤
                remAns.length := by
                simpa [decodeWordListAux, huQ, ttFlatList, k, q2, qw] using hflatLen
              let env3 := q2 :: env2
              have hq2v : evalProg 1 (.var 0) emptyOracle env3 = some (q2, 1) := by
                simpa [env3] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle env3
              have hq2p := evalProg_binary_of (op := .pairW) (f := 2 * q2.length + 8) hq2v
                (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle env3)
                (by simp [binOpCost]; omega)
              have hans3 : evalProg 3 (.fstE (.sndE (.var 3))) emptyOracle env3 = some (remAns, 3) := by
                have u := evalProg_unary_of (op := .sndW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 3 emptyOracle env3) (by omega)
                simpa [env3, env2, env1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
              have hinitP := evalProg_binary_of (op := .pairW) (f := 6 * q2.length + remAns.length + 22)
                hq2p hans3 (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
              rcases evalLoop_peelAns q2 q2 [] remAns env3 (le_refl _)
                  (by simpa [decodeWordList, k] using (show k ≤ remAns.length by omega))
                with ⟨remQ2', sP, _, hP⟩
              have hP' := evalLoop_mono (f₂ := B2 * (16 * (2 * B2 + M) + 80))
                (Nat.mul_le_mul hq2l' (by simp only [List.length_nil, Nat.add_zero]; omega)) hP
              have hpeel := evalProg_loopBits_of
                (f := B2 * (16 * (2 * B2 + M) + 80) + 6 * B2 + M + 30)
                hq2v (by simpa [evalBinOp] using hinitP) (by simpa [decodeWordList, k] using hP') (by omega)
              let peelRes := pairWord (pairWord remQ2' (remAns.take k)) (remAns.drop k)
              let env4 := peelRes :: env3
              have htk4 : evalProg 3 (.sndE (.fstE (.var 0))) emptyOracle env4 = some (remAns.take k, 3) := by
                have u := evalProg_unary_of (op := .fstW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 0 emptyOracle env4) (by omega)
                simpa [env4, peelRes, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
              have hqw4 := evalProg_var_of (f := 1) (by omega) 2 emptyOracle env4
              have hargE2 := evalProg_binary_of (op := .pairW) (f := 6 * M + B2 + 12) hqw4 htk4
                (by simp [binOpCost, env4, env3, env2, List.length_take]; omega)
              simp only [evalBinOp, env4, env3, env2, List.getD_cons_succ, List.getD_cons_zero] at hargE2
              let e2Arg := pairWord qw (remAns.take k)
              have he2Arg_le : e2Arg.length ≤ 6 * M + B2 + 4 := by
                simp only [e2Arg, pairWord_length, List.length_take]; omega
              rcases hep2 e2Arg with ⟨vE, sE, hE, hvE⟩
              have hE' : evalProg E2 (clampVars 1 pep2) emptyOracle (e2Arg :: env4) = some (vE, sE) := by
                have hc1 := evalProg_env_append (pbE2.eval e2Arg.length) 1 (clampVars 1 pep2)
                  emptyOracle [e2Arg] env4 (clampVars_maxVar 1 pep2) rfl
                have hc2 := evalProg_clampVars (pbE2.eval e2Arg.length) 1 pep2 emptyOracle [e2Arg] (by simp)
                rw [List.singleton_append] at hc1
                exact evalProg_mono (by dsimp only [E2]; exact pbE2.eval_mono he2Arg_le)
                  (by rw [hc1, hc2]; exact hE)
              have hletE := evalProg_letE_of (f := E2 + 6 * M + B2 + 16) hargE2 hE' (by omega)
              let env5 := vE :: env4
              have hqTl5 : evalProg 4 (.sndE (.fstE (.fstE (.var 5)))) emptyOracle env5 = some (qTl, 4) := by
                have u1 := evalProg_unary_of (op := .fstW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 5 emptyOracle env5) (by omega)
                have u2 := evalProg_unary_of (op := .fstW) (f := 3) u1 (by omega)
                simpa [env5, env4, env3, env2, env1, evalUnaryOp, hqeq] using
                  evalProg_unary_of (op := .sndW) (f := 4) u2 (by omega)
              have hwTl5 : evalProg 4 (.sndE (.sndE (.fstE (.var 5)))) emptyOracle env5 =
                some (encodeWordList ws2', 4) := by
                have u1 := evalProg_unary_of (op := .fstW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 5 emptyOracle env5) (by omega)
                have u2 := evalProg_unary_of (op := .sndW) (f := 3) u1 (by omega)
                simpa [env5, env4, env3, env2, env1, evalUnaryOp, encodeWordList] using
                  evalProg_unary_of (op := .sndW) (f := 4) u2 (by omega)
              have hprQW' := evalProg_binary_of (op := .pairW) (f := 3 * M + 14) hqTl5 hwTl5
                (by simp [binOpCost]; omega)
              have hdrop5 : evalProg 2 (.sndE (.var 1)) emptyOracle env5 = some (remAns.drop k, 2) := by
                simpa [env5, env4, peelRes, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env5) (by omega)
              have hacc5 : evalProg 3 (.sndE (.sndE (.var 5))) emptyOracle env5 = some (accBits, 3) := by
                have u := evalProg_unary_of (op := .sndW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 5 emptyOracle env5) (by omega)
                simpa [env5, env4, env3, env2, env1, evalUnaryOp] using
                  evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
              have hbit5 : evalProg 5 (.ite (.var 0) (.const [true]) (.const [false])) emptyOracle env5 =
                  some ([ep2 e2Arg], 4) := by
                have hv05 : evalProg 1 (.var 0) emptyOracle env5 = some (vE, 1) := by
                  simpa [env5] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle env5
                cases hb : ep2 e2Arg
                · have hvf : wordToBool vE = false := by rw [hvE, hb]
                  have hbr : evalProg 2 (if wordToBool vE then .const [true] else .const [false])
                      emptyOracle env5 = some ([false], 2) := by
                    rw [hvf]; exact evalProg_const_of (w := [false]) (f := 2) (by simp) emptyOracle env5
                  exact evalProg_ite_of (f := 5) hv05 hbr (by omega)
                · have hvt : wordToBool vE = true := by rw [hvE, hb]
                  have hbr : evalProg 2 (if wordToBool vE then .const [true] else .const [false])
                      emptyOracle env5 = some ([true], 2) := by
                    rw [hvt]; exact evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle env5
                  exact evalProg_ite_of (f := 5) hv05 hbr (by omega)
              have happB := evalProg_binary_of (op := .appendW) (f := M + 14) hacc5 hbit5
                (by simp [binOpCost]; omega)
              have hprAB := evalProg_binary_of (op := .pairW) (f := 4 * M + 22) hdrop5 happB
                (by simp [binOpCost, evalBinOp, List.length_drop]; omega)
              have hprOut := evalProg_binary_of (op := .pairW) (f := 16 * M + 50) hprQW' hprAB
                (by simp [binOpCost, evalBinOp, pairWord_length, List.length_drop]; omega)
              have hl4 := evalProg_letE_of (f := E2 + 22 * M + B2 + 70) hletE hprOut (by omega)
              have hl3 := evalProg_letE_of
                (f := B2 * (16 * (2 * B2 + M) + 80) + E2 + 23 * M + 7 * B2 + 106) hpeel hl4 (by omega)
              have hl2 := evalProg_letE_of
                (f := B2 * (16 * (2 * B2 + M) + 80) + E2 + 23 * M + 8 * B2 + 110) hq2E hl3 (by omega)
              have hl1 := evalProg_letE_of
                (f := B2 * (16 * (2 * B2 + M) + 80) + E2 + 26 * M + 8 * B2 + 128) hprQW hl2 (by omega)
              have hi2 := evalProg_ite_of
                (f := B2 * (16 * (2 * B2 + M) + 80) + E2 + 34 * M + 8 * B2 + 160)
                (f' := .var 1) hispW (by simpa [wordToBool, hbtW, evalBinOp] using hl1) (by omega)
              rcases ih qTl ws2' (remAns.drop k) (accBits ++ [ep2 e2Arg]) env
                (by omega) hwTl_le (by simp at hqx; omega) (by simp; omega)
                (by simp at haccM ⊢; omega) (by simp [decodeWordListAux, huQ] at hlen; exact hlen)
                (by simp [List.length_drop]; omega) with ⟨remQ', remAns', s₂, _, he₂⟩
              have hst' := evalProg_ite_of
                (f := B2 * (16 * (2 * B2 + M) + 80) + E2 + 45 * M + 20 * B2 + 218)
                (f' := .var 1) hispQ (by simpa [wordToBool, hbtQ] using hi2) (by omega)
              have hst_ok : (B2 * (16 * (2 * B2 + M) + 80) + E2 + 45 * M + 20 * B2 + 218) + 1 ≤ stepC := by
                dsimp only [stepC]; omega
              have hres := evalLoop_cons_of (f := (bs.length + 1) * stepC)
                (by simpa [ttEvalStep] using hst') he₂ (add_step_le hst_ok)
              exact ⟨remQ', remAns', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                by simpa [List.length_cons, decodeWordListAux, huQ, ttEvalBits, k, q2, qw, e2Arg,
                  List.append_assoc] using hres⟩

/-- Explicit polynomial clock bound for `ttEvalProg`. -/
private def ttEvalClockBound (pb2 pbE2 : PolyBound) : PolyBound :=
  let C1 := 2 * pb2.c * 3 ^ pb2.d + 4
  let D1 := pb2.d + 1
  let C2 := 2 * pbE2.c * (C1 + 10) ^ pbE2.d + 4
  let D2 := pbE2.d * D1 + 1
  let C := C1 + C2
  let D := max D1 D2
  PolyBound.mk (100 * C * C + 500 * C + 500) (2 * D + 2)

private theorem ttEval_clock_bound (pb2 pbE2 : PolyBound) (M : Nat) :
    let B2 := pb2.eval (3 * M + 1) + 3 * M + 1
    let E2 := pbE2.eval (6 * M + B2 + 4)
    let stepC := B2 * (16 * (2 * B2 + M) + 80) + E2 + 45 * M + 20 * B2 + 220
    M * stepC + 4 * M + 40 ≤ (ttEvalClockBound pb2 pbE2).eval M := by
  intro B2 E2 stepC
  let C1 := 2 * pb2.c * 3 ^ pb2.d + 4
  let D1 := pb2.d + 1
  let C2 := 2 * pbE2.c * (C1 + 10) ^ pbE2.d + 4
  let D2 := pbE2.d * D1 + 1
  let C := C1 + C2
  let D := max D1 D2
  change M * stepC + 4 * M + 40 ≤ (PolyBound.mk (100 * C * C + 500 * C + 500) (2 * D + 2)).eval M
  have hB2 : B2 ≤ C1 * (M + 1) ^ D1 := by
    have hp1 : 1 ≤ (M + 1) ^ pb2.d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hp3 : 1 ≤ 3 ^ pb2.d := Nat.one_le_pow _ _ (by omega)
    have hpow3 : (3 * M + 2) ^ pb2.d ≤ 3 ^ pb2.d * (M + 1) ^ pb2.d := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    have h1 : pb2.eval (3 * M + 1) ≤ 2 * pb2.c * 3 ^ pb2.d * (M + 1) ^ pb2.d := by
      simp only [PolyBound.eval]; rw [show 3 * M + 1 + 1 = 3 * M + 2 by omega]
      have ha : pb2.c * (3 * M + 2) ^ pb2.d ≤ pb2.c * (3 ^ pb2.d * (M + 1) ^ pb2.d) :=
        Nat.mul_le_mul_left _ hpow3
      have hb : pb2.c ≤ pb2.c * (3 ^ pb2.d * (M + 1) ^ pb2.d) :=
        Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
      nlinarith
    have h2 : (M + 1) ^ pb2.d ≤ (M + 1) ^ D1 := Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have h3 : M + 1 ≤ (M + 1) ^ D1 := by
      have := Nat.pow_le_pow_right (Nat.succ_pos M) (show 1 ≤ D1 by omega); simpa using this
    dsimp only [B2, C1]; nlinarith
  have hE2 : E2 ≤ C2 * (M + 1) ^ D2 := by
    have h1 : M + 1 ≤ (M + 1) ^ D1 := by
      have := Nat.pow_le_pow_right (Nat.succ_pos M) (show 1 ≤ D1 by omega); simpa using this
    have harg : 6 * M + B2 + 5 ≤ (C1 + 10) * (M + 1) ^ D1 := by nlinarith
    have hpow : (6 * M + B2 + 5) ^ pbE2.d ≤ (C1 + 10) ^ pbE2.d * (M + 1) ^ (pbE2.d * D1) := by
      calc (6 * M + B2 + 5) ^ pbE2.d ≤ ((C1 + 10) * (M + 1) ^ D1) ^ pbE2.d := Nat.pow_le_pow_left harg _
        _ = (C1 + 10) ^ pbE2.d * ((M + 1) ^ D1) ^ pbE2.d := Nat.mul_pow _ _ _
        _ = (C1 + 10) ^ pbE2.d * (M + 1) ^ (pbE2.d * D1) := by rw [← Nat.pow_mul, Nat.mul_comm D1 pbE2.d]
    have h2 : (M + 1) ^ (pbE2.d * D1) ≤ (M + 1) ^ D2 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hpA : 1 ≤ (C1 + 10) ^ pbE2.d := Nat.one_le_pow _ _ (by omega)
    have hpB : 1 ≤ (M + 1) ^ (pbE2.d * D1) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    dsimp only [E2, PolyBound.eval, C2]
    rw [show 6 * M + B2 + 4 + 1 = 6 * M + B2 + 5 by omega]
    have ha : pbE2.c * (6 * M + B2 + 5) ^ pbE2.d ≤
        pbE2.c * ((C1 + 10) ^ pbE2.d * (M + 1) ^ (pbE2.d * D1)) := Nat.mul_le_mul_left _ hpow
    have hb : pbE2.c ≤ pbE2.c * ((C1 + 10) ^ pbE2.d * (M + 1) ^ (pbE2.d * D1)) :=
      Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) (by omega))
    have hc : 2 * pbE2.c * (C1 + 10) ^ pbE2.d * (M + 1) ^ (pbE2.d * D1) ≤
        (2 * pbE2.c * (C1 + 10) ^ pbE2.d + 4) * (M + 1) ^ D2 :=
      Nat.mul_le_mul (by omega) h2
    nlinarith
  have hQ : (M + 1) ^ (2 * D + 2) = ((M + 1) ^ D * (M + 1)) * ((M + 1) ^ D * (M + 1)) := by
    rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
  have hD1 : (M + 1) ^ D1 ≤ (M + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hD2 : (M + 1) ^ D2 ≤ (M + 1) ^ D := Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  have hB2' : B2 ≤ C * (M + 1) ^ D := le_trans hB2 (Nat.mul_le_mul (by omega) hD1)
  have hE2' : E2 ≤ C * (M + 1) ^ D := le_trans hE2 (Nat.mul_le_mul (by omega) hD2)
  have hM1 : M + 1 ≤ (M + 1) ^ D := by
    have : 1 ≤ D := le_trans (show 1 ≤ D1 by omega) (le_max_left _ _)
    have := Nat.pow_le_pow_right (Nat.succ_pos M) this; simpa using this
  have hP1 : 1 ≤ (M + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hstep : stepC ≤ (48 * C * C + 200 * C + 265) * ((M + 1) ^ D * (M + 1) ^ D) := by
    have h1 : B2 * (16 * (2 * B2 + M) + 80) ≤
        (C * (M + 1) ^ D) * ((32 * C + 96) * (M + 1) ^ D) := Nat.mul_le_mul hB2' (by nlinarith)
    have h2 : (C * (M + 1) ^ D) * ((32 * C + 96) * (M + 1) ^ D) =
        (32 * C * C + 96 * C) * ((M + 1) ^ D * (M + 1) ^ D) := by ring
    have h3 : E2 + 45 * M + 20 * B2 + 220 ≤ (21 * C + 265) * ((M + 1) ^ D * (M + 1) ^ D) := by
      have : (M + 1) ^ D ≤ (M + 1) ^ D * (M + 1) ^ D := Nat.le_mul_of_pos_right _ (by omega)
      nlinarith
    dsimp only [stepC]; nlinarith
  have hP2 : (M + 1) * ((M + 1) ^ D * (M + 1) ^ D) ≤ (M + 1) ^ (2 * D + 2) := by
    rw [hQ]; have : (M + 1) ^ D * (M + 1) ^ D * (M + 1) ≤ (M + 1) ^ D * (M + 1) * ((M + 1) ^ D * (M + 1)) := by
      have : 1 ≤ M + 1 := by omega
      nlinarith
    nlinarith
  have hMstep : M * stepC ≤ (48 * C * C + 200 * C + 265) * (M + 1) ^ (2 * D + 2) :=
    calc M * stepC ≤ (M + 1) * ((48 * C * C + 200 * C + 265) * ((M + 1) ^ D * (M + 1) ^ D)) :=
          Nat.mul_le_mul (by omega) (by nlinarith)
      _ = (48 * C * C + 200 * C + 265) * ((M + 1) * ((M + 1) ^ D * (M + 1) ^ D)) := by ring
      _ ≤ (48 * C * C + 200 * C + 265) * (M + 1) ^ (2 * D + 2) := Nat.mul_le_mul_left _ hP2
  have hC : 8 ≤ C := by dsimp only [C, C1, C2]; omega
  have hMle2 : M + 1 ≤ (M + 1) ^ (2 * D + 2) := by
    have := Nat.pow_le_pow_right (Nat.succ_pos M) (show 1 ≤ 2 * D + 2 by omega); simpa using this
  simp only [PolyBound.eval]; nlinarith

private theorem ttEval_polyFn {pqf2 pep2 : OracleProg} {pb2 pbE2 : PolyBound}
    {qf2 : Word → Word} {ep2 : Lang}
    (hqf2 : ComputesInPoly pqf2 emptyOracle pb2 qf2)
    (hep2 : DecidesInPoly pep2 emptyOracle pbE2 ep2) :
    ∃ (evalFn : Word → Word), PolyFn evalFn ∧
      ∀ qs1 (ws2 : List Word) ansAll,
        ws2.length = (decodeWordList qs1).length →
        (ttFlatList qf2 (decodeWordList qs1) ws2).length ≤ ansAll.length →
        evalFn (pairWord (pairWord qs1 (encodeWordList ws2)) ansAll) =
          ttEvalBits qf2 ep2 (decodeWordList qs1) ws2 ansAll := by
  let pbClock : PolyBound := ttEvalClockBound pb2 pbE2
  let evalFn : Word → Word := fun z =>
    match evalProg (pbClock.eval z.length) (ttEvalProg pqf2 pep2) emptyOracle [z] with
    | some (res, _) => res | none => []
  refine ⟨evalFn, simClock_polyFn (ttEvalProg pqf2 pep2) pbClock, fun qs1 ws2 ansAll hlen hflat => ?_⟩
  let z := pairWord (pairWord qs1 (encodeWordList ws2)) ansAll
  have hqM : qs1.length ≤ z.length := by simp [z, pairWord_length]; omega
  have hwM : (encodeWordList ws2).length ≤ z.length := by simp [z, pairWord_length]; omega
  have haM : ansAll.length ≤ z.length := by simp [z, pairWord_length]; omega
  rcases evalLoop_ttEval hqf2 hep2 z.length qs1 qs1 ws2 ansAll [] [z] hqM hwM (le_refl _) haM
    (by simp; omega) hlen hflat with ⟨remQ', remAns', sL, _, hL⟩
  have h1 : evalProg 3 (.fstE (.fstE (.var 0))) emptyOracle [z] = some (qs1, 3) := by
    have u := evalProg_unary_of (op := .fstW) (f := 3)
      (evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)) (by omega)
    simpa [evalUnaryOp, z] using u
  have h2a := evalProg_unary_of (op := .fstW) (f := 2)
    (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)
  have h2b := evalProg_binary_of (op := .pairW) (f := 2 * ansAll.length + 10)
    (evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega))
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle [z])
    (by simp [binOpCost, evalUnaryOp, z]; omega)
  have hinit : ∃ sI, evalProg (4 * z.length + 22)
      (.pairE (.fstE (.var 0)) (.pairE (.sndE (.var 0)) (.const []))) emptyOracle [z] =
      some (pairWord (pairWord qs1 (encodeWordList ws2)) (pairWord ansAll []), sI) := by
    have u := evalProg_binary_of (op := .pairW) (f := 4 * z.length + 22) h2a h2b
      (by simp [binOpCost, evalUnaryOp, evalBinOp, z, pairWord_length]; omega)
    exact ⟨_, by simpa [evalUnaryOp, evalBinOp, z] using u⟩
  rcases hinit with ⟨sI, hinitE⟩
  let B2 := pb2.eval (3 * z.length + 1) + 3 * z.length + 1
  let E2 := pbE2.eval (6 * z.length + B2 + 4)
  let stepC := B2 * (16 * (2 * B2 + z.length) + 80) + E2 + 45 * z.length + 20 * B2 + 220
  have hL' : evalLoop (z.length * stepC) qs1
      (pairWord (pairWord qs1 (encodeWordList ws2)) (pairWord ansAll []))
      (ttEvalStep pqf2 pep2) emptyOracle [z] =
      some (pairWord (pairWord remQ' []) (pairWord remAns' ([] ++ ttEvalBits qf2 ep2
        (decodeWordList qs1) ws2 ansAll)), sL) :=
    evalLoop_mono (Nat.mul_le_mul_right stepC hqM) hL
  have hlb := evalProg_loopBits_of (f := z.length * stepC + 4 * z.length + 30) h1 hinitE hL'
    (by omega)
  have hs1 := evalProg_unary_of (op := .sndW) (f := z.length * stepC + 4 * z.length + 34) hlb
    (by omega)
  have hclk_le : z.length * stepC + 4 * z.length + 34 + 1 ≤ pbClock.eval z.length := by
    have hclk : z.length * stepC + 4 * z.length + 40 ≤ pbClock.eval z.length :=
      ttEval_clock_bound pb2 pbE2 z.length
    have hsub : z.length * stepC + 4 * z.length + 34 + 1 ≤ z.length * stepC + 4 * z.length + 40 := by
      rw [Nat.add_assoc (z.length * stepC), Nat.add_assoc (z.length * stepC),
          Nat.add_assoc (z.length * stepC)]
      exact Nat.add_le_add_left (by omega) _
    exact le_trans hsub hclk
  have hs2 := evalProg_unary_of (op := .sndW) (f := pbClock.eval z.length) hs1 hclk_le
  simp only [evalUnaryOp, sndWord_pairWord, List.nil_append] at hs2
  dsimp only [evalFn]; rw [ttEvalProg, hs2]

/-- Reflexivity of `≤_{tt}^{SN}`. -/
theorem snTruthTableRed_refl (A : Lang) : SNTruthTableRed A A :=
  snBtt_imp_snTruthTable (snManyOne_imp_snBtt1 (snManyOneRed_refl A))

/-- **Unconditional transitivity of `≤_{tt}^{SN}`** (Long 1982, Theorem 3.1): `A ≤_{tt}^{SN} B` and
`B ≤_{tt}^{SN} C` imply `A ≤_{tt}^{SN} C`. -/
theorem snTruthTableRed_trans {A B C : Lang}
    (hAB : SNTruthTableRed A B) (hBC : SNTruthTableRed B C) :
    SNTruthTableRed A C := by
  rcases hAB with ⟨vp1, qf1, ep1, pb1, hvp1, hqf1, hep1, htot1, hcon1⟩
  rcases hBC with ⟨vp2, qf2, ep2, pb2, hvp2, hqf2, hep2, htot2, hcon2⟩
  rcases polyFn_length_bound hqf1 with ⟨pbQ1, hpbQ1⟩
  rcases hqf2 with ⟨pqf2, pbQF2, _, hcompQF2⟩
  rcases hep2 with ⟨pep2, pbE2, _, hdecE2⟩
  let Chk2 : Lang := fun z => vp2 z && decide ((sndWord z).length ≤ pb2.eval (fstWord z).length)
  have hChk2 : InP Chk2 := inP_and hvp2 (inP_snd_length_le_polyBound pb2)
  rcases hChk2 with ⟨pChk2, pbChk2, _, hdecChk2⟩
  rcases ttCheck_inP hdecChk2 with ⟨chkList, hChkListInP, hChkListSound, hChkListComp⟩
  rcases ttFlat_polyFn hcompQF2 with ⟨flatFn, hFlatPoly, hFlatSpec⟩
  rcases ttEval_polyFn hcompQF2 hdecE2 with ⟨evalFn, hEvalPoly, hEvalSpec⟩
  let fW1 : Word → Word := fun z => fstWord (sndWord z)
  let fW2 : Word → Word := fun z => sndWord (sndWord z)
  let fXW1 : Word → Word := fun z => pairWord (fstWord z) (fW1 z)
  let fQs1 : Word → Word := fun z => qf1 (fXW1 z)
  have hfW1 : PolyFn fW1 := polyFn_comp polyFn_fst polyFn_snd
  have hfW2 : PolyFn fW2 := polyFn_comp polyFn_snd polyFn_snd
  have hfXW1 : PolyFn fXW1 := polyFn_pair polyFn_fst hfW1
  have hfQs1 : PolyFn fQs1 := polyFn_comp hqf1 hfXW1
  let vp : Lang := fun z =>
    (vp1 (fXW1 z) && decide ((fW1 z).length ≤ pb1.eval (fstWord z).length)) &&
      chkList (pairWord (fQs1 z) (fW2 z))
  have hvp : InP vp := inP_and
    (inP_and (inP_comp_polyFn hvp1 hfXW1)
      (by simpa [fW1] using inP_comp_polyFn (inP_snd_length_le_polyBound pb1) (polyFn_pair polyFn_fst hfW1)))
    (inP_comp_polyFn hChkListInP (polyFn_pair hfQs1 hfW2))
  let qf : Word → Word := fun z => flatFn (pairWord (fQs1 z) (fW2 z))
  have hqf : PolyFn qf := polyFn_comp hFlatPoly (polyFn_pair hfQs1 hfW2)
  let ep : Lang := fun z =>
    ep1 (pairWord (fXW1 (fstWord z)) (evalFn (pairWord (pairWord (fQs1 (fstWord z)) (fW2 (fstWord z))) (sndWord z))))
  have hep : InP ep := inP_comp_polyFn hep1
    (polyFn_pair (polyFn_comp hfXW1 polyFn_fst)
      (polyFn_comp hEvalPoly
        (polyFn_pair (polyFn_pair (polyFn_comp hfQs1 polyFn_fst) (polyFn_comp hfW2 polyFn_fst)) polyFn_snd)))
  let pbQlen : PolyBound := pbQ1.comp ((PolyBound.linear 2).add pb1)
  let pbW2each : PolyBound := (pb2.comp pbQlen).mul (PolyBound.const 2) |>.add (PolyBound.const 2)
  let pbWit : PolyBound := (pb1.add pb1).add ((pbQlen.mul pbW2each).add (PolyBound.const 4))
  refine ⟨vp, qf, ep, pbWit, hvp, hqf, hep, ?_, ?_⟩
  · intro x
    rcases htot1 x with ⟨w1, hw1, hvp1_ok⟩
    let qs1Word := qf1 (pairWord x w1)
    let qs1 := decodeWordList qs1Word
    have hexWs : ∀ l : List Word, ∃ ws : List Word,
        ws.length = l.length ∧
        (∀ i (hi : i < l.length),
          (ws.getD i []).length ≤ pb2.eval (l.getD i []).length ∧
          vp2 (pairWord (l.getD i []) (ws.getD i [])) = true) := by
      intro l; induction l with
      | nil => exact ⟨[], rfl, fun i hi => by simp at hi⟩
      | cons q l' ihl =>
          rcases htot2 q with ⟨w2, hw2, hvp2'⟩
          rcases ihl with ⟨ws', hwl, hok⟩
          refine ⟨w2 :: ws', by simp [hwl], fun i hi => ?_⟩
          cases i with
          | zero => simp [hw2, hvp2']
          | succ j => exact hok j (by simp at hi; omega)
    rcases hexWs qs1 with ⟨ws2, hwsLen, hwsOk⟩
    have hxw1 : (pairWord x w1).length ≤ ((PolyBound.linear 2).add pb1).eval x.length := by
      have ha := (PolyBound.linear 2).le_add pb1 x.length
      simp only [PolyBound.eval_linear] at ha; rw [pairWord_length]; omega
    have hq1_le : qs1Word.length ≤ pbQlen.eval x.length :=
      le_trans (hpbQ1 _) (le_trans (pbQ1.eval_mono hxw1) (pbQ1.le_comp _ _))
    have hws2_enc : (encodeWordList ws2).length ≤ (pbQlen.mul pbW2each).eval x.length := by
      have hsub : ∀ (l ws : List Word), ws.length = l.length →
          (∀ q ∈ l, q.length ≤ qs1Word.length) →
          (∀ i (hi : i < l.length), (ws.getD i []).length ≤ pb2.eval (l.getD i []).length) →
          (encodeWordList ws).length ≤ l.length * (2 * pb2.eval qs1Word.length + 1) := by
        intro l; induction l with
        | nil => intro ws hl _ _; cases ws <;> simp [encodeWordList] at hl ⊢
        | cons q l' ihl =>
            intro ws hl hql hwl; cases ws with
            | nil => simp at hl
            | cons w ws' =>
                have hq0 : q.length ≤ qs1Word.length := hql q (List.mem_cons_self ..)
                have hw0 : w.length ≤ pb2.eval q.length := by simpa using hwl 0 (by simp)
                have hw0' : w.length ≤ pb2.eval qs1Word.length := le_trans hw0 (pb2.eval_mono hq0)
                have hrest := ihl ws' (by simp at hl; omega)
                  (fun u hu => hql u (List.mem_cons_of_mem _ hu))
                  (fun i hi => by simpa using hwl (i + 1) (by simp; omega))
                simp only [encodeWordList, pairWord_length, List.length_cons]; nlinarith
      have hql : ∀ q ∈ qs1, q.length ≤ qs1Word.length := by
        have haux : ∀ (k : Nat) (u : Word), ∀ q ∈ decodeWordListAux k u, q.length ≤ u.length := by
          intro k; induction k with
          | zero => intro u q hq; simp [decodeWordListAux] at hq
          | succ k ihk =>
              intro u q hq; simp only [decodeWordListAux] at hq; cases hu : unpairWord u with
              | none => rw [hu] at hq; cases hq
              | some p =>
                  rcases p with ⟨h, t⟩; rw [hu] at hq; have hueq := unpairWord_sound hu
                  have hlen_u : u.length = 2 * h.length + t.length + 1 := by rw [hueq, pairWord_length]
                  rcases List.mem_cons.mp hq with rfl | hr
                  · omega
                  · have := ihk t q hr; omega
        exact haux qs1Word.length qs1Word
      have h1 := hsub qs1 ws2 hwsLen hql (fun i hi => (hwsOk i hi).1)
      have hlen_qs : qs1.length ≤ pbQlen.eval x.length :=
        le_trans (decodeWordList_length_le qs1Word) hq1_le
      have h2 : 2 * pb2.eval qs1Word.length + 1 ≤ pbW2each.eval x.length := by
        have hc := le_trans (pb2.eval_mono hq1_le) (pb2.le_comp pbQlen x.length)
        have hm := (pb2.comp pbQlen).le_mul (PolyBound.const 2) x.length
        have ha := ((pb2.comp pbQlen).mul (PolyBound.const 2)).le_add (PolyBound.const 2) x.length
        simp only [PolyBound.eval_const] at hm ha; dsimp only [pbW2each]; omega
      exact le_trans h1 (le_trans (Nat.mul_le_mul hlen_qs h2) (pbQlen.le_mul pbW2each x.length))
    refine ⟨pairWord w1 (encodeWordList ws2), ?_, ?_⟩
    · have h1 := pb1.le_add pb1 x.length
      have h2 := (pbQlen.mul pbW2each).le_add (PolyBound.const 4) x.length
      have h3 := (pb1.add pb1).le_add ((pbQlen.mul pbW2each).add (PolyBound.const 4)) x.length
      simp only [PolyBound.eval_const] at h2; rw [pairWord_length]; dsimp only [pbWit]; omega
    · have hchk : chkList (pairWord qs1Word (encodeWordList ws2)) = true :=
        hChkListComp qs1Word ws2 hwsLen (fun i hi => by
          have hhi : i < qs1.length := by rw [← hwsLen]; exact hi
          have hok := hwsOk i hhi
          simp only [Chk2, fstWord_pairWord, sndWord_pairWord]
          exact (Bool.and_eq_true _ _).mpr ⟨hok.2, decide_eq_true hok.1⟩)
      simp only [vp, fXW1, fQs1, fW1, fW2, fstWord_pairWord, sndWord_pairWord, qs1Word,
        hvp1_ok, hw1, decide_true, Bool.and_self, hchk]
  · intro x w _ hvp_ok
    simp only [vp, fXW1, fQs1, fW1, fW2, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      decide_eq_true_eq] at hvp_ok
    rcases hvp_ok with ⟨⟨hvp1_ok, hw1⟩, hchk⟩
    rcases hChkListSound (qf1 (pairWord x (fstWord w))) (sndWord w) hchk with ⟨ws2, hwsEq, hwsLen, hwsOk⟩
    have hq_eq : qf (pairWord x w) =
      encodeWordList (ttFlatList qf2 (decodeWordList (qf1 (pairWord x (fstWord w)))) ws2) := by
      dsimp only [qf, fQs1, fW2, fXW1, fW1]; simp only [fstWord_pairWord, sndWord_pairWord]
      rw [hwsEq]; exact hFlatSpec _ ws2 hwsLen
    have hdec_q : decodeWordList (qf (pairWord x w)) =
      ttFlatList qf2 (decodeWordList (qf1 (pairWord x (fstWord w)))) ws2 := by
      rw [hq_eq, decodeWordList_encodeWordList]
    have hev : evalFn (pairWord (pairWord (qf1 (pairWord x (fstWord w))) (sndWord w))
        ((decodeWordList (qf (pairWord x w))).map C)) =
        (decodeWordList (qf1 (pairWord x (fstWord w)))).map B := by
      rw [hwsEq, hdec_q]
      rw [hEvalSpec _ ws2 _ hwsLen (by simp)]
      have hspec := ttEvalBits_spec hcon2 (decodeWordList (qf1 (pairWord x (fstWord w)))) ws2 [] hwsLen.symm
        (fun i hi => by
          have hk := hwsOk i (by omega)
          simp only [Chk2, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hk
          exact ⟨hk.2, hk.1⟩)
      simpa using hspec
    dsimp only [ep, fXW1, fQs1, fW1, fW2]
    simp only [fstWord_pairWord, sndWord_pairWord]
    rw [hev]
    exact hcon1 x (fstWord w) hw1 hvp1_ok

/-- **Flagship Theorem 1B (`long82_sn_transitivity_and_lattice`)**: unconditional reflexivity and
transitivity of `≤_m^{SN}`, `≤_{tt}^{SN}`, and `≤_T^{SN}`, together with the complete inclusion
lattice (`≤_m^p ⊆ ≤_m^{SN} ⊆ ≤_{1-tt}^{SN} ⊆ ≤_{tt}^{SN} ⊆ ≤_T^{SN}`, `≤_T^p ⊆ ≤_T^{SN}`,
`≤_{tt}^p ⊆ ≤_{tt}^{SN}`, and `A ≤_T^{SN} ∅ ↔ A ∈ NP ∩ co-NP`). -/
theorem long82_sn_transitivity_and_lattice :
    ((∀ A, SNManyOneRed A A) ∧ (∀ A B C, SNManyOneRed A B → SNManyOneRed B C → SNManyOneRed A C)) ∧
    ((∀ A, SNTruthTableRed A A) ∧ (∀ A B C, SNTruthTableRed A B → SNTruthTableRed B C → SNTruthTableRed A C)) ∧
    ((∀ A, SNTuringRed A A) ∧ (∀ A B C, SNTuringRed A B → SNTuringRed B C → SNTuringRed A C)) ∧
    (∀ A B, PolyManyOneRed A B → SNManyOneRed A B) ∧
    (∀ A B, SNManyOneRed A B → SNBttRed 1 A B) ∧
    (∀ k A B, SNBttRed k A B → SNTruthTableRed A B) ∧
    (∀ A B, SNTruthTableRed A B → SNTuringRed A B) ∧
    (∀ A B, PolyTruthTableRed A B → SNTruthTableRed A B) ∧
    (∀ A B, PolyTuringRed A B → SNTuringRed A B) ∧
    (∀ A, SNTuringRed A emptyOracle ↔ InNP A ∧ InCoNP A) :=
  ⟨⟨snManyOneRed_refl, fun _ _ _ => snManyOneRed_trans⟩,
    ⟨snTruthTableRed_refl, fun _ _ _ => snTruthTableRed_trans⟩,
    ⟨snTuringRed_refl, fun _ _ _ => snTuringRed_trans⟩,
    fun _ _ => polyManyOne_imp_snManyOne,
    fun _ _ => snManyOne_imp_snBtt1,
    fun _ _ _ => snBtt_imp_snTruthTable,
    fun _ _ => snTruthTable_imp_snTuring,
    fun _ _ => polyTruthTable_imp_snTruthTable,
    fun _ _ => polyTuring_imp_snTuring,
    snTuring_empty_iff_np_inter_conp⟩

/-! ## Section 2: Unconditional Strict Separations in `EEXP = DTIME(2^{2^{O(n)}})` -/

/-- LSB-first binary successor on words. -/
def incWord : Word → Word
  | [] => [true]
  | false :: rest => true :: rest
  | true :: rest => false :: incWord rest

/-- `bitsToNat (incWord w) = bitsToNat w + 1`. -/
theorem bitsToNat_incWord (w : Word) : bitsToNat (incWord w) = bitsToNat w + 1 := by
  induction w with
  | nil => simp [incWord, bitsToNat]
  | cons b bs ih => cases b <;> simp [incWord, bitsToNat, ih] <;> omega

/-- Length bound for `incWord`. -/
theorem incWord_length_le (w : Word) : (incWord w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [incWord]
  | cons b bs ih => cases b <;> simp [incWord]; omega

/-- `incWord` matches `natToBits (n + 1)` on canonical binary words `natToBits n`. -/
theorem incWord_natToBits (n : Nat) : incWord (natToBits n) = natToBits (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToBits, incWord]
      | succ m =>
          rw [natToBits]
          rcases Nat.mod_two_eq_zero_or_one (m + 1) with h0 | h1
          · have h2 : (m + 2) % 2 = 1 := by omega
            have hd : (m + 2) / 2 = (m + 1) / 2 := by omega
            rw [show (m + 1 + 1) = m + 2 from rfl, natToBits]
            simp [h0, h2, hd, incWord]
          · have h2 : (m + 2) % 2 = 0 := by omega
            have hd : (m + 2) / 2 = (m + 1) / 2 + 1 := by omega
            rw [show (m + 1 + 1) = m + 2 from rfl, natToBits]
            have hrec := ih ((m + 1) / 2) (by omega)
            simp [h1, h2, hd, incWord, hrec]

/-- Drop the final bit of a binary word. -/
def dropLastWord : Word → Word
  | [] => []
  | [_] => []
  | b :: b2 :: rest => b :: dropLastWord (b2 :: rest)

/-- `dropLastWord (w ++ [true]) = w`. -/
@[simp] theorem dropLastWord_append_true (w : Word) : dropLastWord (w ++ [true]) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases bs with
      | nil => rfl
      | cons b2 bs' => simpa [dropLastWord] using ih

/-- `dropLastWord` never increases length. -/
theorem dropLastWord_length_le : ∀ w : Word, (dropLastWord w).length ≤ w.length
  | [] => by simp [dropLastWord]
  | [_] => by simp [dropLastWord]
  | _ :: b2 :: rest => by
      have ih := dropLastWord_length_le (b2 :: rest)
      simp only [dropLastWord, List.length_cons] at ih ⊢; omega

private theorem natToBits_pos_eq {n : Nat} (h : n ≠ 0) :
    natToBits n = ((n % 2 == 1) :: natToBits (n / 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [natToBits]

/-- Every word `w` satisfies `natToBits (bitsToNat (w ++ [true])) = w ++ [true]`. -/
theorem natToBits_append_true (w : Word) :
    natToBits (bitsToNat (w ++ [true])) = w ++ [true] := by
  induction w with
  | nil => simp [bitsToNat, natToBits]
  | cons b bs ih =>
      have hpos : 0 < bitsToNat (bs ++ [true]) := by
        clear ih
        induction bs with
        | nil => simp [bitsToNat]
        | cons c cs ihc =>
            cases c
            · simpa [bitsToNat] using ihc
            · simp [bitsToNat]
      have hstep : bitsToNat ((b :: bs) ++ [true]) =
          (if b then 1 else 0) + 2 * bitsToNat (bs ++ [true]) := by
        simp [bitsToNat]
      have hne : (if b then 1 else 0) + 2 * bitsToNat (bs ++ [true]) ≠ 0 := by
        cases b
        · simp; omega
        · simp
      rw [hstep, natToBits_pos_eq hne]
      cases b
      · simp [ih]
      · have hdiv : (1 + 2 * bitsToNat (bs ++ [true])) / 2 = bitsToNat (bs ++ [true]) := by omega
        simp [hdiv, ih]

/-- Value bound: `bitsToNat w < 2 ^ w.length`. -/
theorem bitsToNat_lt_pow (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Splitting a word into its even-indexed and odd-indexed bits. -/
def unzipBits : Word → Word × Word
  | [] => ([], [])
  | [b] => ([b], [])
  | b0 :: b1 :: rest =>
      let p := unzipBits rest
      (b0 :: p.1, b1 :: p.2)

/-- Interleaving two words (padding with `false` as needed) to invert `unzipBits` on `bitsToNat`. -/
def zipBits : Word → Word → Word
  | [], [] => []
  | [], b1 :: r1 => false :: b1 :: zipBits [] r1
  | b0 :: r0, [] => b0 :: false :: zipBits r0 []
  | b0 :: r0, b1 :: r1 => b0 :: b1 :: zipBits r0 r1

/-- Appending trailing `false` bits leaves `bitsToNat` unchanged. -/
theorem bitsToNat_append_false (w : Word) : bitsToNat (w ++ [false]) = bitsToNat w := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih => simp [bitsToNat, ih]

/-- `bitsToNat` of `unzipBits (zipBits u v)` recovers `bitsToNat u` and `bitsToNat v`. -/
theorem bitsToNat_unzipBits_zipBits (u v : Word) :
    bitsToNat (unzipBits (zipBits u v)).1 = bitsToNat u ∧
    bitsToNat (unzipBits (zipBits u v)).2 = bitsToNat v := by
  induction u generalizing v with
  | nil =>
      induction v with
      | nil => simp [zipBits, unzipBits, bitsToNat]
      | cons b1 r1 ihv =>
          rcases ihv with ⟨h1, h2⟩
          simp [zipBits, unzipBits, bitsToNat, h1, h2]
  | cons b0 r0 ihu =>
      cases v with
      | nil =>
          rcases ihu [] with ⟨h1, h2⟩
          simp [zipBits, unzipBits, bitsToNat, h1, h2]
      | cons b1 r1 =>
          rcases ihu r1 with ⟨h1, h2⟩
          simp [zipBits, unzipBits, bitsToNat, h1, h2]

private theorem bitsToNat_zipBits_ge_right (u v : Word) :
    bitsToNat v ≤ bitsToNat (zipBits u v) := by
  induction u generalizing v with
  | nil =>
      induction v with
      | nil => simp [zipBits, bitsToNat]
      | cons b1 r1 ihv =>
          simp only [zipBits, bitsToNat]
          cases b1 <;> simp <;> omega
  | cons b0 r0 ihu =>
      cases v with
      | nil => simp [bitsToNat]
      | cons b1 r1 =>
          have ih := ihu r1
          simp only [zipBits, bitsToNat]
          cases b0 <;> cases b1 <;> simp <;> omega

private theorem bitsToNat_unzipBits_append_false :
    ∀ (ys : Word) (k : Nat),
      bitsToNat (unzipBits (ys ++ List.replicate k false)).1 = bitsToNat (unzipBits ys).1 ∧
      bitsToNat (unzipBits (ys ++ List.replicate k false)).2 = bitsToNat (unzipBits ys).2
  | [], k => by
      have hall : ∀ m, bitsToNat (unzipBits (List.replicate m false)).1 = 0 ∧
          bitsToNat (unzipBits (List.replicate m false)).2 = 0 := by
        intro m; induction m using Nat.strong_induction_on with
        | h m ihm =>
            match m with
            | 0 => simp [unzipBits, bitsToNat]
            | 1 => simp [unzipBits, bitsToNat]
            | m + 2 =>
                simp only [List.replicate_succ, unzipBits, bitsToNat]
                rcases ihm m (by omega) with ⟨h1, h2⟩; simp [h1, h2]
      simpa [unzipBits, bitsToNat] using hall k
  | [b], 0 => by simp
  | [b], k + 1 => by
      have hall := bitsToNat_unzipBits_append_false [] k
      simp only [List.nil_append, unzipBits, bitsToNat] at hall
      simp [List.replicate_succ, unzipBits, bitsToNat, hall.1, hall.2]
  | b0 :: b1 :: rest, k => by
      have ih := bitsToNat_unzipBits_append_false rest k
      simp [unzipBits, bitsToNat, ih.1, ih.2]

/-- Stripping trailing `false` bits via `natToBits (bitsToNat xs)` preserves `bitsToNat` of both
halves of `unzipBits`. -/
private theorem bitsToNat_unzipBits_natToBits (xs : Word) :
    bitsToNat (unzipBits (natToBits (bitsToNat xs))).1 = bitsToNat (unzipBits xs).1 ∧
    bitsToNat (unzipBits (natToBits (bitsToNat xs))).2 = bitsToNat (unzipBits xs).2 := by
  have hpad : ∀ ys : Word, ∃ k, ys = natToBits (bitsToNat ys) ++ List.replicate k false := by
    intro ys; induction ys with
    | nil => exact ⟨0, by simp [bitsToNat, natToBits]⟩
    | cons y ys ih =>
        rcases ih with ⟨k, hk⟩
        by_cases h0 : bitsToNat (y :: ys) = 0
        · have hy : y = false := by cases y <;> simp [bitsToNat] at h0 ⊢
          have hys : bitsToNat ys = 0 := by simp [bitsToNat, hy] at h0; omega
          rw [h0]; simp only [natToBits, List.nil_append]
          rw [hys] at hk; simp only [natToBits, List.nil_append] at hk
          exact ⟨k + 1, by rw [hy, hk, List.replicate_succ]⟩
        · have hstep : natToBits (bitsToNat (y :: ys)) = y :: natToBits (bitsToNat ys) := by
            rw [natToBits_pos_eq h0]
            cases y
            · have hm : bitsToNat (false :: ys) % 2 = 0 := by simp [bitsToNat]
              have hd : bitsToNat (false :: ys) / 2 = bitsToNat ys := by simp [bitsToNat]
              simp [hm, hd]
            · have hm : bitsToNat (true :: ys) % 2 = 1 := by simp [bitsToNat]
              have hd : bitsToNat (true :: ys) / 2 = bitsToNat ys := by simp [bitsToNat]; omega
              simp [hm, hd]
          exact ⟨k, by rw [hstep, List.cons_append, ← hk]⟩
  rcases hpad xs with ⟨k, hk⟩
  have h1 := bitsToNat_unzipBits_append_false (natToBits (bitsToNat xs)) k
  rw [← hk] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

private theorem le_bitsToNat_replicate_true (r : Nat) :
    r ≤ bitsToNat (List.replicate r true) := by
  induction r with
  | zero => simp [bitsToNat]
  | succ k ih => simp [List.replicate_succ, bitsToNat]; omega

/-- For any `(a, b, r)`, there exists `e ≥ r` whose 3-way `unzipBits` projection yields `(a, b)`. -/
theorem exists_index_pair (a b r : Nat) :
    ∃ e : Nat, r ≤ e ∧
      bitsToNat (unzipBits (natToBits e)).1 = a ∧
      bitsToNat (unzipBits (unzipBits (natToBits e)).2).1 = b := by
  let w := zipBits (natToBits a) (zipBits (natToBits b) (List.replicate r true))
  refine ⟨bitsToNat w, ?_, ?_, ?_⟩
  · exact le_trans (le_bitsToNat_replicate_true r)
      (le_trans (bitsToNat_zipBits_ge_right _ _) (bitsToNat_zipBits_ge_right _ _))
  · rw [(bitsToNat_unzipBits_natToBits w).1, (bitsToNat_unzipBits_zipBits _ _).1, bitsToNat_natToBits]
  · have heq : bitsToNat (unzipBits (natToBits (bitsToNat w))).2 =
        bitsToNat (zipBits (natToBits b) (List.replicate r true)) :=
      (bitsToNat_unzipBits_natToBits w).2.trans (bitsToNat_unzipBits_zipBits _ _).2
    rw [← (bitsToNat_unzipBits_natToBits _).1, heq, (bitsToNat_unzipBits_natToBits _).1,
      (bitsToNat_unzipBits_zipBits _ _).1, bitsToNat_natToBits]

/-- For any `(a, b, c, r)`, there exists `e ≥ r` whose 4-way `unzipBits` projection yields `(a, b, c)`. -/
theorem exists_index_triple (a b c r : Nat) :
    ∃ e : Nat, r ≤ e ∧
      bitsToNat (unzipBits (natToBits e)).1 = a ∧
      bitsToNat (unzipBits (unzipBits (natToBits e)).2).1 = b ∧
      bitsToNat (unzipBits (unzipBits (unzipBits (natToBits e)).2).2).1 = c := by
  let w3 := zipBits (natToBits c) (List.replicate r true)
  let w2 := zipBits (natToBits b) w3
  let w := zipBits (natToBits a) w2
  refine ⟨bitsToNat w, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_bitsToNat_replicate_true r)
      (le_trans (bitsToNat_zipBits_ge_right _ _)
        (le_trans (bitsToNat_zipBits_ge_right _ _) (bitsToNat_zipBits_ge_right _ _)))
  · rw [(bitsToNat_unzipBits_natToBits w).1, (bitsToNat_unzipBits_zipBits _ _).1, bitsToNat_natToBits]
  · have heq : bitsToNat (unzipBits (natToBits (bitsToNat w))).2 = bitsToNat w2 :=
      (bitsToNat_unzipBits_natToBits w).2.trans (bitsToNat_unzipBits_zipBits _ _).2
    rw [← (bitsToNat_unzipBits_natToBits _).1, heq, (bitsToNat_unzipBits_natToBits w2).1,
      (bitsToNat_unzipBits_zipBits _ _).1, bitsToNat_natToBits]
  · have heq2 : bitsToNat (unzipBits (natToBits (bitsToNat w))).2 = bitsToNat w2 :=
      (bitsToNat_unzipBits_natToBits w).2.trans (bitsToNat_unzipBits_zipBits _ _).2
    have heq3 : bitsToNat (unzipBits (unzipBits (natToBits (bitsToNat w))).2).2 = bitsToNat w3 := by
      rw [← (bitsToNat_unzipBits_natToBits _).2, heq2, (bitsToNat_unzipBits_natToBits w2).2,
        (bitsToNat_unzipBits_zipBits _ _).2]
    rw [← (bitsToNat_unzipBits_natToBits _).1, heq3, (bitsToNat_unzipBits_natToBits w3).1,
      (bitsToNat_unzipBits_zipBits _ _).1, bitsToNat_natToBits]

/-! ### Oracle-Free Programs for `incWord`, `dropLastWord`, `unzipBits`, and `doubleWord` -/

/-- Oracle-free program computing `incWord (var 0)`. -/
def incWordProg : OracleProg :=
  .letE (.loopBits (.var 0) (.pairE (.const [true]) (.const []))
      (.ite (.fstE (.var 1))
        (.ite (.var 0)
          (.pairE (.const [true]) (.appendE (.sndE (.var 1)) (.const [false])))
          (.pairE (.const []) (.appendE (.sndE (.var 1)) (.const [true]))))
        (.pairE (.const []) (.appendE (.sndE (.var 1)) (.var 0)))))
    (.ite (.fstE (.var 0)) (.appendE (.sndE (.var 0)) (.const [true])) (.sndE (.var 0)))

/-- `incWordProg` is oracle-free. -/
theorem incWordProg_oracleFree : OracleFree incWordProg := by
  simp [incWordProg, OracleFree]

/-- Evaluation bound for `incWordProg`. -/
theorem evalProg_incWord (w : Word) (env : List Word) :
    ∃ s, s ≤ (w.length + 1) * (4 * w.length + 40) ∧
      evalProg ((w.length + 1) * (4 * w.length + 40)) incWordProg emptyOracle (w :: env) =
        some (incWord w, s) := by
  have hloop : ∀ (xs acc : Word) (c : Bool),
      ∃ s, s ≤ xs.length * (4 * (acc.length + xs.length) + 32) ∧
        evalLoop (xs.length * (4 * (acc.length + xs.length) + 32)) xs
          (pairWord (if c then [true] else []) acc)
          (.ite (.fstE (.var 1))
            (.ite (.var 0)
              (.pairE (.const [true]) (.appendE (.sndE (.var 1)) (.const [false])))
              (.pairE (.const []) (.appendE (.sndE (.var 1)) (.const [true]))))
            (.pairE (.const []) (.appendE (.sndE (.var 1)) (.var 0))))
          emptyOracle (w :: env) =
          some (if c then
              (if xs.all id then pairWord [true] (acc ++ List.replicate xs.length false)
               else pairWord [] (acc ++ incWord xs))
            else pairWord [] (acc ++ xs), s) := by
    intro xs; induction xs with
    | nil =>
        intro acc c; cases c <;> exact ⟨0, by simp, by simp [evalLoop]⟩
    | cons b bs ih =>
        intro acc c
        let e1 := [b] :: pairWord (if c then [true] else []) acc :: w :: env
        have hfst : evalProg 2 (.fstE (.var 1)) emptyOracle e1 = some (if c then [true] else [], 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle e1 = some (acc, 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hv0 : evalProg 1 (.var 0) emptyOracle e1 = some ([b], 1) := by
          simpa [e1] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e1
        cases c with
        | false =>
            have happ := evalProg_binary_of (op := .appendW) (f := acc.length + 10) hsnd hv0
              (by simp [binOpCost]; omega)
            have hpr := evalProg_binary_of (op := .pairW) (f := 2 * acc.length + 18)
              (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e1) happ
              (by simp [binOpCost, evalBinOp]; omega)
            have hst := evalProg_ite_of (f := 2 * acc.length + 24)
              (t := .ite (.var 0) (.pairE (.const [true]) (.appendE (.sndE (.var 1)) (.const [false])))
                (.pairE (.const []) (.appendE (.sndE (.var 1)) (.const [true]))))
              hfst (by simpa [wordToBool, evalBinOp] using hpr) (by omega)
            rcases ih (acc ++ [b]) false with ⟨s2, _, he2⟩
            have hres := evalLoop_cons_of (f := (bs.length + 1) * (4 * (acc.length + (bs.length + 1)) + 32))
              hst he2 (by simp only [List.length_append, List.length_singleton]; nlinarith)
            exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
              by simpa [List.length_cons, List.append_assoc] using hres⟩
        | true =>
            cases b with
            | false =>
                have happ := evalProg_binary_of (op := .appendW) (f := acc.length + 10) hsnd
                  (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e1)
                  (by simp [binOpCost]; omega)
                have hpr := evalProg_binary_of (op := .pairW) (f := 2 * acc.length + 18)
                  (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e1) happ
                  (by simp [binOpCost, evalBinOp]; omega)
                have hi2 := evalProg_ite_of (f := 2 * acc.length + 22)
                  (t := .pairE (.const [true]) (.appendE (.sndE (.var 1)) (.const [false])))
                  hv0 (by simpa [wordToBool, evalBinOp] using hpr) (by omega)
                have hst := evalProg_ite_of (f := 2 * acc.length + 28)
                  (f' := .pairE (.const []) (.appendE (.sndE (.var 1)) (.var 0)))
                  hfst (by simpa [wordToBool] using hi2) (by omega)
                rcases ih (acc ++ [true]) false with ⟨s2, _, he2⟩
                have hres := evalLoop_cons_of (f := (bs.length + 1) * (4 * (acc.length + (bs.length + 1)) + 32))
                  hst he2 (by simp only [List.length_append, List.length_singleton]; nlinarith)
                exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                  by simpa [List.length_cons, incWord, List.append_assoc] using hres⟩
            | true =>
                have happ := evalProg_binary_of (op := .appendW) (f := acc.length + 10) hsnd
                  (evalProg_const_of (w := [false]) (f := 2) (by simp) emptyOracle e1)
                  (by simp [binOpCost]; omega)
                have hpr := evalProg_binary_of (op := .pairW) (f := 2 * acc.length + 20)
                  (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e1) happ
                  (by simp [binOpCost, evalBinOp]; omega)
                have hi2 := evalProg_ite_of (f := 2 * acc.length + 24)
                  (f' := .pairE (.const []) (.appendE (.sndE (.var 1)) (.const [true])))
                  hv0 (by simpa [wordToBool, evalBinOp] using hpr) (by omega)
                have hst := evalProg_ite_of (f := 2 * acc.length + 30)
                  (f' := .pairE (.const []) (.appendE (.sndE (.var 1)) (.var 0)))
                  hfst (by simpa [wordToBool] using hi2) (by omega)
                rcases ih (acc ++ [false]) true with ⟨s2, _, he2⟩
                have hres := evalLoop_cons_of (f := (bs.length + 1) * (4 * (acc.length + (bs.length + 1)) + 32))
                  hst he2 (by simp only [List.length_append, List.length_singleton]; nlinarith)
                refine ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, ?_⟩
                cases hall : bs.all id
                · simp only [hall, Bool.false_eq_true, ↓reduceIte] at hres
                  simpa [List.length_cons, incWord, hall, List.append_assoc] using hres
                · simp only [hall, ↓reduceIte] at hres
                  simpa [List.length_cons, List.replicate_succ, hall, List.append_assoc] using hres
  have hv0 := evalProg_var_of (f := 1) (by omega) 0 emptyOracle (w :: env)
  have hinit := evalProg_binary_of (op := .pairW) (f := 10)
    (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle (w :: env))
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (w :: env))
    (by simp [binOpCost])
  rcases hloop w [] true with ⟨sL, _, hL⟩
  simp only [List.length_nil, Nat.zero_add, ↓reduceIte, List.nil_append] at hL
  have hlb := evalProg_loopBits_of (f := w.length * (4 * w.length + 32) + 16) hv0
    (by simpa [evalBinOp] using hinit) hL (by nlinarith)
  cases hall : w.all id
  · simp only [hall, Bool.false_eq_true, ↓reduceIte] at hlb
    let e2 := pairWord [] (incWord w) :: w :: env
    have hf2 : evalProg 2 (.fstE (.var 0)) emptyOracle e2 = some ([], 2) := by
      simpa [e2, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2) (by omega)
    have hs2 : evalProg 2 (.sndE (.var 0)) emptyOracle e2 = some (incWord w, 2) := by
      simpa [e2, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2) (by omega)
    have hi := evalProg_ite_of (f := 8) (t := .appendE (.sndE (.var 0)) (.const [true]))
      hf2 (by simpa [wordToBool] using hs2) (by omega)
    have hres := evalProg_letE_of (f := (w.length + 1) * (4 * w.length + 40)) hlb hi (by nlinarith)
    exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [incWordProg] using hres⟩
  · simp only [hall, ↓reduceIte] at hlb
    have hinc_all : incWord w = List.replicate w.length false ++ [true] := by
      have hgen : ∀ u : Word, u.all id = true → incWord u = List.replicate u.length false ++ [true] := by
        intro u; induction u with
        | nil => intro _; simp [incWord]
        | cons b bs ih =>
            intro hu; simp only [List.all_cons, id_eq, Bool.and_eq_true] at hu
            rw [hu.1]; simp [incWord, List.replicate_succ, ih hu.2]
      exact hgen w hall
    let e2 := pairWord [true] (List.replicate w.length false) :: w :: env
    have hf2 : evalProg 2 (.fstE (.var 0)) emptyOracle e2 = some ([true], 2) := by
      simpa [e2, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2) (by omega)
    have hs2 : evalProg 2 (.sndE (.var 0)) emptyOracle e2 = some (List.replicate w.length false, 2) := by
      simpa [e2, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2) (by omega)
    have happ := evalProg_binary_of (op := .appendW) (f := w.length + 10) hs2
      (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e2)
      (by simp [binOpCost]; omega)
    have hi := evalProg_ite_of (f := w.length + 16) (f' := .sndE (.var 0))
      hf2 (by simpa [wordToBool, evalBinOp] using happ) (by omega)
    have hres := evalProg_letE_of (f := (w.length + 1) * (4 * w.length + 40)) hlb hi (by nlinarith)
    exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [incWordProg, hinc_all] using hres⟩

/-- Oracle-free program computing `dropLastWord (var 0)`. -/
private def dropLastProg : OracleProg :=
  .sndE (.loopBits (.var 0) (.pairE (.const []) (.const []))
    (.ite (.fstE (.var 1))
      (.pairE (.unary (.consBit true) (.var 0)) (.appendE (.sndE (.var 1)) (.unary .tailW (.fstE (.var 1)))))
      (.pairE (.unary (.consBit true) (.var 0)) (.const []))))

private theorem dropLastProg_oracleFree : OracleFree dropLastProg := by
  simp [dropLastProg, OracleFree]

private theorem evalProg_dropLast (w : Word) (env : List Word) :
    ∃ s, s ≤ (w.length + 1) * (4 * w.length + 44) ∧
      evalProg ((w.length + 1) * (4 * w.length + 44)) dropLastProg emptyOracle (w :: env) =
        some (dropLastWord w, s) := by
  have hloop : ∀ (xs acc : Word) (prev : Option Bool),
      ∃ s, s ≤ xs.length * (4 * (acc.length + xs.length) + 36) ∧
        evalLoop (xs.length * (4 * (acc.length + xs.length) + 36)) xs
          (pairWord (match prev with | none => [] | some p => [true, p]) acc)
          (.ite (.fstE (.var 1))
            (.pairE (.unary (.consBit true) (.var 0)) (.appendE (.sndE (.var 1)) (.unary .tailW (.fstE (.var 1)))))
            (.pairE (.unary (.consBit true) (.var 0)) (.const [])))
          emptyOracle (w :: env) =
          some (match prev with
            | none =>
                match xs.getLast? with
                | none => pairWord [] acc
                | some l => pairWord [true, l] (dropLastWord xs)
            | some p =>
                pairWord [true, (p :: xs).getLast (List.cons_ne_nil p xs)]
                  (acc ++ dropLastWord (p :: xs)), s) := by
    intro xs; induction xs with
    | nil =>
        intro acc prev; cases prev <;> exact ⟨0, by simp, by simp [evalLoop, dropLastWord]⟩
    | cons b bs ih =>
        intro acc prev
        let e1 := [b] :: pairWord (match prev with | none => [] | some p => [true, p]) acc :: w :: env
        have hv0 : evalProg 1 (.var 0) emptyOracle e1 = some ([b], 1) := by
          simpa [e1] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e1
        have hfst : evalProg 2 (.fstE (.var 1)) emptyOracle e1 =
            some (match prev with | none => [] | some p => [true, p], 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hcb : evalProg 2 (.unary (.consBit true) (.var 0)) emptyOracle e1 = some ([true, b], 2) := by
          simpa [evalUnaryOp] using evalProg_unary_of (op := .consBit true) (f := 2) hv0 (by omega)
        cases prev with
        | none =>
            have hpr := evalProg_binary_of (op := .pairW) (f := 10) hcb
              (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e1)
              (by simp [binOpCost])
            have hst := evalProg_ite_of (f := 16)
              (t := .pairE (.unary (.consBit true) (.var 0)) (.appendE (.sndE (.var 1)) (.unary .tailW (.fstE
                (.var 1)))))
              hfst (by simpa [wordToBool, evalBinOp] using hpr) (by omega)
            rcases ih [] (some b) with ⟨s2, _, he2⟩
            have hres := evalLoop_cons_of (f := (bs.length + 1) * (4 * (acc.length + (bs.length + 1)) + 36))
              hst (evalLoop_mono (f₂ := bs.length * (4 * (acc.length + (bs.length + 1)) + 36))
                (Nat.mul_le_mul_left _ (by simp; omega)) he2) (by nlinarith)
            have hgl : (b :: bs).getLast? = some ((b :: bs).getLast (List.cons_ne_nil b bs)) :=
              List.getLast?_eq_some_getLast (List.cons_ne_nil b bs)
            exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
              by simpa [List.length_cons, hgl] using hres⟩
        | some p =>
            have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle e1 = some (acc, 2) := by
              simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
            have htl : evalProg 3 (.unary .tailW (.fstE (.var 1))) emptyOracle e1 = some ([p], 3) := by
              simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 3) hfst (by omega)
            have happ := evalProg_binary_of (op := .appendW) (f := acc.length + 10) hsnd htl
              (by simp [binOpCost]; omega)
            have hpr := evalProg_binary_of (op := .pairW) (f := 2 * acc.length + 24) hcb happ
              (by simp [binOpCost, evalBinOp]; omega)
            have hst := evalProg_ite_of (f := 2 * acc.length + 30)
              (f' := .pairE (.unary (.consBit true) (.var 0)) (.const []))
              hfst (by simpa [wordToBool, evalBinOp] using hpr) (by omega)
            rcases ih (acc ++ [p]) (some b) with ⟨s2, _, he2⟩
            have hres := evalLoop_cons_of (f := (bs.length + 1) * (4 * (acc.length + (bs.length + 1)) + 36))
              hst he2 (by simp only [List.length_append, List.length_singleton]; nlinarith)
            have hgl : (p :: b :: bs).getLast (List.cons_ne_nil p (b :: bs)) =
                (b :: bs).getLast (List.cons_ne_nil b bs) := rfl
            exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
              by simpa [List.length_cons, dropLastWord, hgl, List.append_assoc] using hres⟩
  have hv0 := evalProg_var_of (f := 1) (by omega) 0 emptyOracle (w :: env)
  have hinit := evalProg_binary_of (op := .pairW) (f := 8)
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (w :: env))
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (w :: env))
    (by simp [binOpCost])
  rcases hloop w [] none with ⟨sL, _, hL⟩
  have hlb := evalProg_loopBits_of (f := w.length * (4 * w.length + 36) + 14) hv0
    (by simpa [evalBinOp] using hinit) (by simpa using hL) (by nlinarith)
  have hres := evalProg_unary_of (op := .sndW) (f := (w.length + 1) * (4 * w.length + 44)) hlb (by nlinarith)
  refine ⟨_, (evalProg_steps_le_fuel hres).2, ?_⟩
  cases hlast : w.getLast? with
  | none =>
      have hw0 : w = [] := List.getLast?_eq_none_iff.mp hlast
      subst hw0; simpa [dropLastProg, evalUnaryOp, dropLastWord] using hres
  | some l =>
      rw [hlast] at hres; simpa [dropLastProg, evalUnaryOp] using hres

/-- Oracle-free program computing `pairWord (unzipBits (var 0)).1 (unzipBits (var 0)).2`. -/
def unzipBitsProg : OracleProg :=
  .sndE (.loopBits (.var 0) (.pairE (.const []) (.pairE (.const []) (.const [])))
    (.ite (.fstE (.var 1))
      (.pairE (.const [])
        (.pairE (.fstE (.sndE (.var 1))) (.appendE (.sndE (.sndE (.var 1))) (.var 0))))
      (.pairE (.const [true])
        (.pairE (.appendE (.fstE (.sndE (.var 1))) (.var 0)) (.sndE (.sndE (.var 1)))))))

/-- `unzipBitsProg` is oracle-free. -/
theorem unzipBitsProg_oracleFree : OracleFree unzipBitsProg := by
  simp [unzipBitsProg, OracleFree]

/-- Evaluation bound for `unzipBitsProg`. -/
theorem evalProg_unzipBits (w : Word) (env : List Word) :
    ∃ s, s ≤ (w.length + 1) * (8 * w.length + 48) ∧
      evalProg ((w.length + 1) * (8 * w.length + 48)) unzipBitsProg emptyOracle (w :: env) =
        some (pairWord (unzipBits w).1 (unzipBits w).2, s) := by
  have hstep1 : ∀ (x : Bool) (u0 u1 : Word) (od : Bool),
      ∃ s1, s1 ≤ 8 * (u0.length + u1.length) + 36 ∧
        evalProg (8 * (u0.length + u1.length) + 36)
          (.ite (.fstE (.var 1))
            (.pairE (.const [])
              (.pairE (.fstE (.sndE (.var 1))) (.appendE (.sndE (.sndE (.var 1))) (.var 0))))
            (.pairE (.const [true])
              (.pairE (.appendE (.fstE (.sndE (.var 1))) (.var 0)) (.sndE (.sndE (.var 1))))))
          emptyOracle ([x] :: pairWord (if od then [true] else []) (pairWord u0 u1) :: w :: env) =
          some (pairWord (if !od then [true] else [])
            (if od then pairWord u0 (u1 ++ [x]) else pairWord (u0 ++ [x]) u1), s1) := by
    intro x u0 u1 od
    let e1 := [x] :: pairWord (if od then [true] else []) (pairWord u0 u1) :: w :: env
    have hv0 : evalProg 1 (.var 0) emptyOracle e1 = some ([x], 1) := by
      simpa [e1] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e1
    have hfst : evalProg 2 (.fstE (.var 1)) emptyOracle e1 =
        some (if od then [true] else [], 2) := by
      simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
    have ha0 : evalProg 3 (.fstE (.sndE (.var 1))) emptyOracle e1 = some (u0, 3) := by
      have u := evalProg_unary_of (op := .sndW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
      simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
    have ha1 : evalProg 3 (.sndE (.sndE (.var 1))) emptyOracle e1 = some (u1, 3) := by
      have u := evalProg_unary_of (op := .sndW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
      simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
    cases od with
    | false =>
        have happ := evalProg_binary_of (op := .appendW) (f := u0.length + 10) ha0 hv0
          (by simp [binOpCost]; omega)
        have hp1 := evalProg_binary_of (op := .pairW) (f := 3 * u0.length + u1.length + 20) happ ha1
          (by simp [binOpCost, evalBinOp]; omega)
        have hp2 := evalProg_binary_of (op := .pairW) (f := 5 * u0.length + 2 * u1.length + 30)
          (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e1) hp1
          (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
        have hst := evalProg_ite_of (f := 8 * (u0.length + u1.length) + 36)
          (t := .pairE (.const []) (.pairE (.fstE (.sndE (.var 1))) (.appendE (.sndE (.sndE (.var 1))) (.var 0))))
          hfst (by simpa [wordToBool, evalBinOp] using hp2) (by omega)
        exact ⟨_, (evalProg_steps_le_fuel hst).2, by simpa [e1] using hst⟩
    | true =>
        have happ := evalProg_binary_of (op := .appendW) (f := u1.length + 10) ha1 hv0
          (by simp [binOpCost]; omega)
        have hp1 := evalProg_binary_of (op := .pairW) (f := 2 * u0.length + 2 * u1.length + 20) ha0 happ
          (by simp [binOpCost, evalBinOp]; omega)
        have hp2 := evalProg_binary_of (op := .pairW) (f := 4 * u0.length + 3 * u1.length + 30)
          (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e1) hp1
          (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
        have hst := evalProg_ite_of (f := 8 * (u0.length + u1.length) + 36)
          (f' := .pairE (.const [true]) (.pairE (.appendE (.fstE (.sndE (.var 1))) (.var 0)) (.sndE (.sndE (.var 1)))))
          hfst (by simpa [wordToBool, evalBinOp] using hp2) (by omega)
        exact ⟨_, (evalProg_steps_le_fuel hst).2, by simpa [e1] using hst⟩
  have hloop : ∀ (n : Nat) (xs a0 a1 : Word) (odd : Bool), xs.length ≤ n →
      ∃ s, s ≤ xs.length * (8 * (a0.length + a1.length + xs.length) + 40) ∧
        evalLoop (xs.length * (8 * (a0.length + a1.length + xs.length) + 40)) xs
          (pairWord (if odd then [true] else []) (pairWord a0 a1))
          (.ite (.fstE (.var 1))
            (.pairE (.const [])
              (.pairE (.fstE (.sndE (.var 1))) (.appendE (.sndE (.sndE (.var 1))) (.var 0))))
            (.pairE (.const [true])
              (.pairE (.appendE (.fstE (.sndE (.var 1))) (.var 0)) (.sndE (.sndE (.var 1))))))
          emptyOracle (w :: env) =
          some (pairWord (if (odd ^^ (xs.length % 2 == 1)) then [true] else [])
            (if odd then pairWord (a0 ++ (unzipBits xs).2) (a1 ++ (unzipBits xs).1)
             else pairWord (a0 ++ (unzipBits xs).1) (a1 ++ (unzipBits xs).2)), s) := by
    intro n; induction n with
    | zero =>
        intro xs a0 a1 odd hlen
        have h0 : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
        subst h0; cases odd <;> exact ⟨0, by simp, by simp [evalLoop, unzipBits]⟩
    | succ n ih =>
        intro xs a0 a1 odd hlen
        match xs with
        | [] => cases odd <;> exact ⟨0, by simp, by simp [evalLoop, unzipBits]⟩
        | [b] =>
            rcases hstep1 b a0 a1 odd with ⟨s1, _, hs1⟩
            have hnil : evalLoop 0 []
                (pairWord (if !odd then [true] else [])
                  (if odd then pairWord a0 (a1 ++ [b]) else pairWord (a0 ++ [b]) a1))
                (.ite (.fstE (.var 1))
                  (.pairE (.const [])
                    (.pairE (.fstE (.sndE (.var 1))) (.appendE (.sndE (.sndE (.var 1))) (.var 0))))
                  (.pairE (.const [true])
                    (.pairE (.appendE (.fstE (.sndE (.var 1))) (.var 0)) (.sndE (.sndE (.var 1))))))
                emptyOracle (w :: env) =
                some (pairWord (if !odd then [true] else [])
                  (if odd then pairWord a0 (a1 ++ [b]) else pairWord (a0 ++ [b]) a1), 0) := by
              simp [evalLoop]
            have hres := evalLoop_cons_of (f := 1 * (8 * (a0.length + a1.length + 1) + 40))
              hs1 hnil (by omega)
            cases odd <;> exact ⟨_, by simp only [List.length_singleton]; exact evalLoop_steps_le_fuel hres,
              by simpa [List.length_singleton, unzipBits] using hres⟩
        | b0 :: b1 :: rest =>
            cases odd with
            | false =>
                rcases hstep1 b0 a0 a1 false with ⟨s1, _, hs1⟩
                rcases hstep1 b1 (a0 ++ [b0]) a1 true with ⟨s2, _, hs2⟩
                rcases ih rest (a0 ++ [b0]) (a1 ++ [b1]) false (by simp at hlen; omega) with ⟨s3, _, hs3⟩
                have htail := evalLoop_cons_of
                  (f := (rest.length + 1) * (8 * (a0.length + a1.length + (rest.length + 2)) + 40))
                  hs2
                  (evalLoop_mono (f₂ := rest.length * (8 * (a0.length + a1.length + (rest.length + 2)) + 40))
                    (Nat.mul_le_mul_left _ (by simp only [List.length_append, List.length_singleton]; omega)) hs3)
                  (by simp only [List.length_append, List.length_singleton]; nlinarith)
                have hres := evalLoop_cons_of
                  (f := (rest.length + 2) * (8 * (a0.length + a1.length + (rest.length + 2)) + 40))
                  hs1 htail (by nlinarith)
                have hmod : (rest.length + 2) % 2 = rest.length % 2 := by omega
                exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                  by simpa [List.length_cons, unzipBits, hmod, List.append_assoc] using hres⟩
            | true =>
                rcases hstep1 b0 a0 a1 true with ⟨s1, _, hs1⟩
                rcases hstep1 b1 a0 (a1 ++ [b0]) false with ⟨s2, _, hs2⟩
                rcases ih rest (a0 ++ [b1]) (a1 ++ [b0]) true (by simp at hlen; omega) with ⟨s3, _, hs3⟩
                have htail := evalLoop_cons_of
                  (f := (rest.length + 1) * (8 * (a0.length + a1.length + (rest.length + 2)) + 40))
                  hs2
                  (evalLoop_mono (f₂ := rest.length * (8 * (a0.length + a1.length + (rest.length + 2)) + 40))
                    (Nat.mul_le_mul_left _ (by simp only [List.length_append, List.length_singleton]; omega)) hs3)
                  (by simp only [List.length_append, List.length_singleton]; nlinarith)
                have hres := evalLoop_cons_of
                  (f := (rest.length + 2) * (8 * (a0.length + a1.length + (rest.length + 2)) + 40))
                  hs1 htail (by nlinarith)
                have hmod : (rest.length + 2) % 2 = rest.length % 2 := by omega
                exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                  by simpa [List.length_cons, unzipBits, hmod, List.append_assoc] using hres⟩
  have hv0 := evalProg_var_of (f := 1) (by omega) 0 emptyOracle (w :: env)
  have hinit := evalProg_binary_of (op := .pairW) (f := 14)
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (w :: env))
    (evalProg_binary_of (op := .pairW) (f := 8)
      (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (w :: env))
      (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (w :: env))
      (by simp [binOpCost]))
    (by simp [binOpCost, evalBinOp])
  rcases hloop w.length w [] [] false (le_refl _) with ⟨sL, _, hL⟩
  have hlb := evalProg_loopBits_of (f := w.length * (8 * w.length + 40) + 20) hv0
    (by simpa [evalBinOp] using hinit) (by simpa using hL) (by nlinarith)
  have hres := evalProg_unary_of (op := .sndW) (f := (w.length + 1) * (8 * w.length + 48)) hlb (by nlinarith)
  exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [unzipBitsProg, evalUnaryOp] using hres⟩

/-- Oracle-free program producing `List.replicate (2 ^ (var 0).length) true`. -/
def doubleProg : OracleProg :=
  .loopBits (.var 0) (.const [true]) (.appendE (.var 1) (.var 1))

/-- `doubleProg` is oracle-free. -/
theorem doubleProg_oracleFree : OracleFree doubleProg := by
  simp [doubleProg, OracleFree]

/-- Evaluation bound for `doubleProg`. -/
theorem evalProg_double (w : Word) (env : List Word) :
    ∃ s, s ≤ 4 * 2 ^ w.length + 10 * w.length + 10 ∧
      evalProg (4 * 2 ^ w.length + 10 * w.length + 10) doubleProg emptyOracle (w :: env) =
        some (List.replicate (2 ^ w.length) true, s) := by
  have hloop : ∀ (xs : Word) (m : Nat),
      ∃ s, s ≤ 4 * m * (2 ^ xs.length - 1) + 8 * xs.length ∧
        evalLoop (4 * m * (2 ^ xs.length - 1) + 8 * xs.length) xs (List.replicate m true)
          (.appendE (.var 1) (.var 1)) emptyOracle (w :: env) =
          some (List.replicate (m * 2 ^ xs.length) true, s) := by
    intro xs; induction xs with
    | nil => intro m; exact ⟨0, by simp, by simp [evalLoop]⟩
    | cons b bs ih =>
        intro m
        let e1 := [b] :: List.replicate m true :: w :: env
        have hv1 : evalProg 1 (.var 1) emptyOracle e1 = some (List.replicate m true, 1) := by
          simpa [e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1
        have hst := evalProg_binary_of (op := .appendW) (f := 2 * m + 6) hv1 hv1
          (by simp [binOpCost]; omega)
        have hrep : List.replicate m true ++ List.replicate m true = List.replicate (2 * m) true := by
          rw [← List.replicate_add]; congr 1; omega
        rcases ih (2 * m) with ⟨s2, _, he2⟩
        have hp : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ _ (by omega)
        have hpow : 2 * m * 2 ^ bs.length = m * 2 ^ (bs.length + 1) := by rw [Nat.pow_succ]; ring
        have hsub : 4 * (2 * m) * (2 ^ bs.length - 1) + 2 * m ≤
            4 * m * (2 ^ (bs.length + 1) - 1) := by
          have h1 : 2 ^ (bs.length + 1) - 1 = 2 * (2 ^ bs.length - 1) + 1 := by
            rw [Nat.pow_succ]; omega
          rw [h1]; nlinarith
        have hres := evalLoop_cons_of (f := 4 * m * (2 ^ (bs.length + 1) - 1) + 8 * (bs.length + 1))
          (by simpa [evalBinOp, hrep] using hst) he2 (by omega)
        exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
          by simpa [List.length_cons, hpow] using hres⟩
  have hv0 := evalProg_var_of (f := 1) (by omega) 0 emptyOracle (w :: env)
  have hinit := evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle (w :: env)
  rcases hloop w 1 with ⟨sL, _, hL⟩
  have hL' : evalLoop (4 * 2 ^ w.length + 8 * w.length) w [true] (.appendE (.var 1) (.var 1))
      emptyOracle (w :: env) = some (List.replicate (2 ^ w.length) true, sL) := by
    have h1 := evalLoop_mono (f₂ := 4 * 2 ^ w.length + 8 * w.length) (by omega) hL
    simpa only [Nat.one_mul, List.replicate_one] using h1
  have hres := evalProg_loopBits_of (f := 4 * 2 ^ w.length + 10 * w.length + 10) hv0 hinit hL'
    (by omega)
  exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [doubleProg] using hres⟩

/-! ### Reusable Witness-Search Engine (`firstValidWit`) -/

/-- Pure specification of bounded witness search: searches `m = 1, 2, ..., 2 ^ (B + 1) - 1`
(covering every word `w` with `|w| ≤ B` via `w = dropLastWord (natToBits m)`) and returns the first
`w` accepted by `decodeProg (bitsToNat cV)` on `pairWord x w` within `B` steps. -/
def firstValidWitAux (cV x : Word) (B : Nat) : Nat → Word → Option Word
  | 0, _ => none
  | k + 1, cur =>
      let w := dropLastWord cur
      let ok := match evalProg B (decodeProg (bitsToNat cV)) emptyOracle [pairWord x w] with
        | some (v, _) => wordToBool v | none => false
      if ok then some w else firstValidWitAux cV x B k (incWord cur)

/-- Bounded search over all `2 ^ (B + 1)` words of length `≤ B`. -/
def firstValidWit (cV x : Word) (B : Nat) : Option Word :=
  firstValidWitAux cV x B (2 ^ (B + 1)) [true]

/-- Soundness of `firstValidWitAux`. -/
theorem firstValidWitAux_sound (cV x : Word) (B : Nat) :
    ∀ k cur w, firstValidWitAux cV x B k cur = some w →
      ∃ v s, evalProg B (decodeProg (bitsToNat cV)) emptyOracle [pairWord x w] = some (v, s) ∧
        wordToBool v = true := by
  intro k; induction k with
  | zero => intro cur w h; simp [firstValidWitAux] at h
  | succ k ih =>
      intro cur w h; simp only [firstValidWitAux] at h
      cases he : evalProg B (decodeProg (bitsToNat cV)) emptyOracle
          [pairWord x (dropLastWord cur)] with
      | none => simp [he] at h; exact ih _ w h
      | some pr =>
          rcases pr with ⟨v, s⟩
          cases hvb : wordToBool v with
          | true => simp [he, hvb] at h; subst h; exact ⟨v, s, he, hvb⟩
          | false => simp [he, hvb] at h; exact ih _ w h

/-- Completeness of `firstValidWit`: if ANY witness `w` with `|w| ≤ B` is accepted within `B` steps,
`firstValidWit cV x B` returns `some w*`. -/
theorem firstValidWit_complete (cV x : Word) (B : Nat) {w0 : Word}
    (hw0 : w0.length ≤ B)
    (hok : ∃ v s, evalProg B (decodeProg (bitsToNat cV)) emptyOracle [pairWord x w0] = some (v, s) ∧
      wordToBool v = true) :
    ∃ wStar, firstValidWit cV x B = some wStar := by
  have hstep : ∀ (k m : Nat), m ≥ 1 →
      (∃ j < k, ∃ v s,
        evalProg B (decodeProg (bitsToNat cV)) emptyOracle
          [pairWord x (dropLastWord (natToBits (m + j)))] = some (v, s) ∧ wordToBool v = true) →
      ∃ wStar, firstValidWitAux cV x B k (natToBits m) = some wStar := by
    intro k; induction k with
    | zero => rintro m _ ⟨j, hj, _⟩; omega
    | succ k ih =>
        rintro m hm ⟨j, hj, v, s, he, hvb⟩
        simp only [firstValidWitAux]
        by_cases hcur : (match evalProg B (decodeProg (bitsToNat cV)) emptyOracle
            [pairWord x (dropLastWord (natToBits m))] with
            | some (v, _) => wordToBool v | none => false) = true
        · exact ⟨dropLastWord (natToBits m), by simp [hcur]⟩
        · cases j with
          | zero =>
              simp only [Nat.add_zero] at he; rw [he] at hcur; exact absurd hvb hcur
          | succ j' =>
              simp only [hcur, Bool.false_eq_true, ↓reduceIte, incWord_natToBits]
              exact ih (m + 1) (by omega) ⟨j', by omega, v, s,
                by simpa [Nat.add_assoc, Nat.add_comm 1 j'] using he, hvb⟩
  let m0 := bitsToNat (w0 ++ [true])
  have hm0_pos : 1 ≤ m0 := by
    have hpow : ∀ xs : Word, 1 ≤ bitsToNat (xs ++ [true]) := by
      intro xs; induction xs with
      | nil => simp [bitsToNat]
      | cons b bs ihb => cases b <;> simp [bitsToNat]; omega
    exact hpow w0
  have hm0_lt : m0 < 2 ^ (B + 1) := by
    have hlt := bitsToNat_lt_pow (w0 ++ [true])
    have hlen : (w0 ++ [true]).length ≤ B + 1 := by simp; omega
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) hlen)
  have h1 : natToBits 1 = [true] := by simp [natToBits]
  rw [firstValidWit, ← h1]
  rcases hok with ⟨v, s, he, hvb⟩
  exact hstep (2 ^ (B + 1)) 1 (le_refl _) ⟨m0 - 1, by omega, v, s, by
    rw [show 1 + (m0 - 1) = m0 by omega, natToBits_append_true, dropLastWord_append_true]; exact he, hvb⟩

/-- Oracle-free program computing `firstValidWit` from `var 0 = pairWord (pairWord cV bud) x`,
returning `true :: w*` on hit or `[]` on miss. -/
def firstWitProg : OracleProg :=
  .sndE (.loopBits
    (.letE (.unary (.consBit true) (.sndE (.fstE (.var 0)))) (clampVars 1 doubleProg))
    (.pairE (.const [true]) (.const []))
    (.ite (.sndE (.var 1)) (.var 1)
      (.letE (.letE (.fstE (.var 1)) (clampVars 1 dropLastProg))
        (.ite (.unary .tailW (.simProg (.fstE (.fstE (.var 3))) (.pairE (.sndE (.var 3)) (.var 0))
            (.sndE (.fstE (.var 3)))))
          (.pairE (.fstE (.var 2)) (.unary (.consBit true) (.var 0)))
          (.pairE (.letE (.fstE (.var 2)) (clampVars 1 incWordProg)) (.const []))))))

/-- `firstWitProg` is oracle-free. -/
theorem firstWitProg_oracleFree : OracleFree firstWitProg := by
  simp only [firstWitProg, OracleFree, clampVars_oracleFree _ _ doubleProg_oracleFree,
    clampVars_oracleFree _ _ dropLastProg_oracleFree,
    clampVars_oracleFree _ _ incWordProg_oracleFree, and_self]

/-- Evaluation bound for `firstWitProg`. -/
theorem evalProg_firstWit (cV x : Word) (B : Nat) (env : List Word)
    (hcx : cV.length ≤ B) (hxB : x.length ≤ B) (hB : 1 ≤ B) :
    let bud := List.replicate B true
    let z := pairWord (pairWord cV bud) x
    let F := 2 ^ (B + 1) * (16 * (B + 2) * (B + 2) + 80 * (B + 2) + 220) + 40 * (B + 2) + 20
    ∃ s, s ≤ F ∧
      evalProg F firstWitProg emptyOracle (z :: env) =
        some (match firstValidWit cV x B with | none => [] | some w => true :: w, s) := by
  intro bud z F
  let S := 16 * (B + 2) * (B + 2) + 80 * (B + 2) + 200
  have hstep_done : ∀ (ys cur w : Word),
      ∃ s, s ≤ ys.length * 8 ∧
        evalLoop (ys.length * 8) ys (pairWord cur (true :: w))
          (.ite (.sndE (.var 1)) (.var 1)
            (.letE (.letE (.fstE (.var 1)) (clampVars 1 dropLastProg))
              (.ite (.unary .tailW (.simProg (.fstE (.fstE (.var 3))) (.pairE (.sndE (.var 3)) (.var 0))
                  (.sndE (.fstE (.var 3)))))
                (.pairE (.fstE (.var 2)) (.unary (.consBit true) (.var 0)))
                (.pairE (.letE (.fstE (.var 2)) (clampVars 1 incWordProg)) (.const [])))))
          emptyOracle (z :: env) = some (pairWord cur (true :: w), s) := by
    intro ys cur w; induction ys with
    | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
    | cons b bs ih =>
        let e1 := [b] :: pairWord cur (true :: w) :: z :: env
        have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle e1 = some (true :: w, 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hkeep : evalProg 1 (.var 1) emptyOracle e1 = some (pairWord cur (true :: w), 1) := by
          simpa [e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1
        have hst := evalProg_ite_of (f := 6)
          (f' := .letE (.letE (.fstE (.var 1)) (clampVars 1 dropLastProg))
            (.ite (.unary .tailW (.simProg (.fstE (.fstE (.var 3))) (.pairE (.sndE (.var 3)) (.var 0))
                (.sndE (.fstE (.var 3)))))
              (.pairE (.fstE (.var 2)) (.unary (.consBit true) (.var 0)))
              (.pairE (.letE (.fstE (.var 2)) (clampVars 1 incWordProg)) (.const []))))
          hsnd (by simpa [wordToBool] using hkeep) (by omega)
        rcases ih with ⟨s2, _, he2⟩
        have hres := evalLoop_cons_of (f := (bs.length + 1) * 8) hst he2 (by omega)
        exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, hres⟩
  have hloop : ∀ (ys : Word) (m : Nat),
      m ≥ 1 → m + ys.length ≤ 2 ^ (B + 1) + 1 →
      ∃ cur' s, s ≤ ys.length * S ∧
        evalLoop (ys.length * S) ys (pairWord (natToBits m) [])
          (.ite (.sndE (.var 1)) (.var 1)
            (.letE (.letE (.fstE (.var 1)) (clampVars 1 dropLastProg))
              (.ite (.unary .tailW (.simProg (.fstE (.fstE (.var 3))) (.pairE (.sndE (.var 3)) (.var 0))
                  (.sndE (.fstE (.var 3)))))
                (.pairE (.fstE (.var 2)) (.unary (.consBit true) (.var 0)))
                (.pairE (.letE (.fstE (.var 2)) (clampVars 1 incWordProg)) (.const [])))))
          emptyOracle (z :: env) =
          some (pairWord cur'
            (match firstValidWitAux cV x B ys.length (natToBits m) with
             | none => [] | some w => true :: w), s) := by
    intro ys; induction ys with
    | nil => intro m _ _; exact ⟨natToBits m, 0, by simp, by simp [evalLoop, firstValidWitAux]⟩
    | cons b bs ih =>
        intro m hm hmlt
        let cur := natToBits m
        have hmlen : cur.length ≤ B + 2 := by
          have hpow : ∀ n k, n < 2 ^ k → (natToBits n).length ≤ k := by
            intro n; induction n using Nat.strong_induction_on with
            | h n ihn =>
                intro k hlt; cases n with
                | zero => simp [natToBits]
                | succ n' =>
                    cases k with
                    | zero => simp at hlt
                    | succ k' =>
                        rw [natToBits, List.length_cons]
                        have := ihn ((n' + 1) / 2) (by omega) k' (by rw [Nat.pow_succ] at hlt; omega)
                        omega
          have hlt2 : m < 2 ^ (B + 2) := by
            have h1 : 1 ≤ 2 ^ (B + 1) := Nat.one_le_pow _ _ (by omega)
            have h2 : 2 ^ (B + 2) = 2 ^ (B + 1) * 2 := Nat.pow_succ _ _
            simp only [List.length_cons] at hmlt; omega
          exact hpow m (B + 2) hlt2
        let w := dropLastWord cur
        have hwlen : w.length ≤ B + 2 := le_trans (dropLastWord_length_le cur) hmlen
        let e1 := [b] :: pairWord cur [] :: z :: env
        have hsnd1 : evalProg 2 (.sndE (.var 1)) emptyOracle e1 = some ([], 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hfst1 : evalProg 2 (.fstE (.var 1)) emptyOracle e1 = some (cur, 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        rcases evalProg_dropLast cur [] with ⟨sD, _, hD⟩
        have hD' : evalProg ((B + 3) * (4 * (B + 2) + 44)) (clampVars 1 dropLastProg) emptyOracle
            (cur :: e1) = some (w, sD) := by
          have hc1 := evalProg_env_append ((cur.length + 1) * (4 * cur.length + 44)) 1
            (clampVars 1 dropLastProg) emptyOracle [cur] e1 (clampVars_maxVar 1 _) rfl
          have hc2 := evalProg_clampVars ((cur.length + 1) * (4 * cur.length + 44)) 1
            dropLastProg emptyOracle [cur] (by simp)
          rw [List.singleton_append] at hc1
          exact evalProg_mono (f₁ := (cur.length + 1) * (4 * cur.length + 44))
            (Nat.mul_le_mul (by omega) (by omega)) (by rw [hc1, hc2]; exact hD)
        have hletW := evalProg_letE_of (f := (B + 3) * (4 * (B + 2) + 44) + 6) hfst1 hD' (by omega)
        let e2 := w :: e1
        have hcV2 : evalProg 3 (.fstE (.fstE (.var 3))) emptyOracle e2 = some (cV, 3) := by
          have u := evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e2) (by omega)
          simpa [e2, e1, z, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
        have hbud2 : evalProg 3 (.sndE (.fstE (.var 3))) emptyOracle e2 = some (bud, 3) := by
          have u := evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e2) (by omega)
          simpa [e2, e1, z, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
        have hx2 : evalProg 2 (.sndE (.var 3)) emptyOracle e2 = some (x, 2) := by
          simpa [e2, e1, z, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e2) (by omega)
        have hw2 : evalProg 1 (.var 0) emptyOracle e2 = some (w, 1) := by
          simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
        have hxw2 := evalProg_binary_of (op := .pairW) (f := 3 * B + 12) hx2 hw2
          (by simp [binOpCost]; omega)
        have hsim := evalProg_simProg_of (f := 4 * B + 24) hcV2 (by simpa [evalBinOp] using hxw2) hbud2
          (by simp [bud]; omega)
        have hbud_len : bud.length = B := by simp [bud]
        rw [hbud_len] at hsim
        have hcur2 : evalProg 2 (.fstE (.var 2)) emptyOracle e2 = some (cur, 2) := by
          simpa [e2, e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e2) (by omega)
        have hfailStep : ∀ (vCond : Word) (sCond : Nat), wordToBool vCond = false →
            evalProg (4 * B + 26) (.unary .tailW (.simProg (.fstE (.fstE (.var 3)))
              (.pairE (.sndE (.var 3)) (.var 0)) (.sndE (.fstE (.var 3))))) emptyOracle e2 = some (vCond, sCond) →
            ∃ cur' s, s ≤ (bs.length + 1) * S ∧
              evalLoop ((bs.length + 1) * S) (b :: bs) (pairWord cur [])
                (.ite (.sndE (.var 1)) (.var 1)
                  (.letE (.letE (.fstE (.var 1)) (clampVars 1 dropLastProg))
                    (.ite (.unary .tailW (.simProg (.fstE (.fstE (.var 3))) (.pairE (.sndE (.var 3)) (.var 0))
                        (.sndE (.fstE (.var 3)))))
                      (.pairE (.fstE (.var 2)) (.unary (.consBit true) (.var 0)))
                      (.pairE (.letE (.fstE (.var 2)) (clampVars 1 incWordProg)) (.const [])))))
                emptyOracle (z :: env) =
                some (pairWord cur'
                  (match firstValidWitAux cV x B bs.length (natToBits (m + 1)) with
                   | none => [] | some w => true :: w), s) := by
          intro vCond sCond hvf hcond
          rcases evalProg_incWord cur [] with ⟨sI, _, hI⟩
          have hI' : evalProg ((B + 3) * (4 * (B + 2) + 40)) (clampVars 1 incWordProg) emptyOracle
              (cur :: e2) = some (incWord cur, sI) := by
            have hc1 := evalProg_env_append ((cur.length + 1) * (4 * cur.length + 40)) 1
              (clampVars 1 incWordProg) emptyOracle [cur] e2 (clampVars_maxVar 1 _) rfl
            have hc2 := evalProg_clampVars ((cur.length + 1) * (4 * cur.length + 40)) 1
              incWordProg emptyOracle [cur] (by simp)
            rw [List.singleton_append] at hc1
            exact evalProg_mono (f₁ := (cur.length + 1) * (4 * cur.length + 40))
              (Nat.mul_le_mul (by omega) (by omega)) (by rw [hc1, hc2]; exact hI)
          have hletI := evalProg_letE_of (f := (B + 3) * (4 * (B + 2) + 40) + 6) hcur2 hI' (by omega)
          have hprF := evalProg_binary_of (op := .pairW) (f := (B + 3) * (4 * (B + 2) + 40) + 2 * B + 24)
            hletI (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e2)
            (by simp [binOpCost]; have := incWord_length_le cur; omega)
          have hi2 := evalProg_ite_of (f := (B + 3) * (4 * (B + 2) + 40) + 6 * B + 54)
            (t := .pairE (.fstE (.var 2)) (.unary (.consBit true) (.var 0)))
            hcond (by simpa [evalBinOp, hvf] using hprF) (by omega)
          have hbody := evalProg_letE_of (f := (B + 3) * (8 * (B + 2) + 84) + 6 * B + 66) hletW hi2 (by nlinarith)
          have hst := evalProg_ite_of (f := (B + 3) * (8 * (B + 2) + 84) + 6 * B + 72)
            (t := .var 1) hsnd1 (by simpa [wordToBool] using hbody) (by omega)
          rcases ih (m + 1) (by omega) (by simp at hmlt; omega) with ⟨cur', s2, _, he2⟩
          have hst_ok : ((B + 3) * (8 * (B + 2) + 84) + 6 * B + 72) + 1 ≤ S := by dsimp only [S]; nlinarith
          have hres := evalLoop_cons_of (f := (bs.length + 1) * S)
            hst (by simpa [cur, incWord_natToBits] using he2) (add_step_le hst_ok)
          exact ⟨cur', _, evalLoop_steps_le_fuel hres, hres⟩
        cases he : evalProg B (decodeProg (bitsToNat cV)) emptyOracle [pairWord x w] with
        | none =>
            rw [he] at hsim; dsimp only at hsim
            have hcond := evalProg_unary_of (op := .tailW) (f := 4 * B + 26) hsim (by omega)
            rcases hfailStep [] _ rfl (by simpa [evalUnaryOp] using hcond) with ⟨cur', s, hs, hres⟩
            exact ⟨cur', s, by simpa using hs,
              by simpa [List.length_cons, firstValidWitAux, cur, w, he, incWord_natToBits] using hres⟩
        | some pr =>
            rcases pr with ⟨v, _⟩; rw [he] at hsim; dsimp only at hsim
            have hcond := evalProg_unary_of (op := .tailW) (f := 4 * B + 26) hsim (by omega)
            cases hvb : wordToBool v with
            | false =>
                rcases hfailStep v _ hvb (by simpa [evalUnaryOp] using hcond) with ⟨cur', s, hs, hres⟩
                exact ⟨cur', s, by simpa using hs,
                  by simpa [List.length_cons, firstValidWitAux, cur, w, he, hvb, incWord_natToBits] using hres⟩
            | true =>
                have hcb := evalProg_unary_of (op := .consBit true) (f := 2) hw2 (by omega)
                have hprT := evalProg_binary_of (op := .pairW) (f := 3 * B + 20) hcur2 hcb
                  (by simp [binOpCost, evalUnaryOp]; omega)
                have hi2 := evalProg_ite_of (f := 7 * B + 50)
                  (f' := .pairE (.letE (.fstE (.var 2)) (clampVars 1 incWordProg)) (.const []))
                  hcond (by simpa [evalUnaryOp, evalBinOp, hvb] using hprT) (by omega)
                have hbody := evalProg_letE_of
                  (f := (B + 3) * (4 * (B + 2) + 44) + 7 * B + 60) hletW hi2 (by omega)
                have hst := evalProg_ite_of (f := (B + 3) * (4 * (B + 2) + 44) + 7 * B + 66)
                  (t := .var 1) hsnd1 (by simpa [wordToBool] using hbody) (by omega)
                rcases hstep_done bs cur w with ⟨s2, _, he2⟩
                have hst_ok : ((B + 3) * (4 * (B + 2) + 44) + 7 * B + 66) + 1 ≤ S := by
                  dsimp only [S]; nlinarith
                have he2' := evalLoop_mono (f₂ := bs.length * S)
                  (Nat.mul_le_mul_left _ (by dsimp only [S]; omega)) he2
                have hres := evalLoop_cons_of (f := (bs.length + 1) * S) hst he2' (add_step_le hst_ok)
                exact ⟨cur, _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                  by simpa [List.length_cons, firstValidWitAux, cur, w, he, hvb] using hres⟩
  have hbud0 : evalProg 3 (.sndE (.fstE (.var 0))) emptyOracle (z :: env) = some (bud, 3) := by
    have u := evalProg_unary_of (op := .fstW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle (z :: env)) (by omega)
    simpa [z, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
  have hcb0 : evalProg 4 (.unary (.consBit true) (.sndE (.fstE (.var 0)))) emptyOracle (z :: env) =
      some (true :: bud, 4) := by
    simpa [evalUnaryOp] using evalProg_unary_of (op := .consBit true) (f := 4) hbud0 (by omega)
  rcases evalProg_double (true :: bud) [] with ⟨sD, _, hD⟩
  have hD' : evalProg (4 * 2 ^ (B + 1) + 10 * (B + 1) + 10) (clampVars 1 doubleProg) emptyOracle
      ((true :: bud) :: z :: env) = some (List.replicate (2 ^ (B + 1)) true, sD) := by
    have hc1 := evalProg_env_append (4 * 2 ^ (true :: bud).length + 10 * (true :: bud).length + 10) 1
      (clampVars 1 doubleProg) emptyOracle [true :: bud] (z :: env) (clampVars_maxVar 1 _) rfl
    have hc2 := evalProg_clampVars (4 * 2 ^ (true :: bud).length + 10 * (true :: bud).length + 10) 1
      doubleProg emptyOracle [true :: bud] (by simp)
    rw [List.singleton_append] at hc1
    have hbl : (true :: bud).length = B + 1 := by simp [bud]
    rw [← hbl, hc1, hc2]; exact hD
  have hdrv := evalProg_letE_of (f := 4 * 2 ^ (B + 1) + 10 * (B + 1) + 16) hcb0 hD' (by omega)
  have hinit := evalProg_binary_of (op := .pairW) (f := 10)
    (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle (z :: env))
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (z :: env))
    (by simp [binOpCost])
  have hnat1 : natToBits 1 = [true] := by simp [natToBits]
  rcases hloop (List.replicate (2 ^ (B + 1)) true) 1 (le_refl _) (by simp; omega) with ⟨cur', sL, _, hL⟩
  have hmul_le : 4 * 2 ^ (B + 1) + 2 ^ (B + 1) * S ≤
      2 ^ (B + 1) * (16 * (B + 2) * (B + 2) + 80 * (B + 2) + 220) := by
    have h1 : 4 * 2 ^ (B + 1) + 2 ^ (B + 1) * S = 2 ^ (B + 1) * (S + 4) := by ring
    rw [h1]; exact Nat.mul_le_mul_left _ (by dsimp only [S]; omega)
  have hlb := evalProg_loopBits_of
    (f := 2 ^ (B + 1) * (16 * (B + 2) * (B + 2) + 80 * (B + 2) + 220) + 40 * (B + 2) + 10)
    hdrv (by simpa [evalBinOp] using hinit)
    (by simpa [hnat1, List.length_replicate, firstValidWit] using hL)
    (by omega)
  have hres := evalProg_unary_of (op := .sndW) (f := F) hlb (by dsimp only [F]; omega)
  exact ⟨_, (evalProg_steps_le_fuel hres).2,
    by simpa [firstWitProg, firstValidWit, evalUnaryOp, sndWord_pairWord] using hres⟩

/-! ### Rapidly Growing Stage Tower and Unified Diagonalization Engine -/

/-- Super-exponential tower of stage lengths: `stageLen 0 = 16`,
`stageLen (e + 1) = 2 ^ (stageLen e + 2)`. -/
def stageLen : Nat → Nat
  | 0 => 16
  | e + 1 => 2 ^ (stageLen e + 2)

/-- Canonical stage word `1 ^ (stageLen e)`. -/
def stageWord (e : Nat) : Word := List.replicate (stageLen e) true

/-- `e + 16 ≤ stageLen e` for all `e`. -/
theorem add_le_stageLen (e : Nat) : e + 16 ≤ stageLen e := by
  induction e with
  | zero => simp [stageLen]
  | succ k ih =>
      simp only [stageLen]
      have hpow : ∀ m, m + 1 ≤ 2 ^ m := by
        intro m; induction m with
        | zero => simp
        | succ m' ihm => rw [Nat.pow_succ]; omega
      have := hpow (stageLen k + 2); omega

/-- `stageLen` is strictly increasing. -/
theorem stageLen_strictMono : StrictMono stageLen := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  simp only [stageLen]
  have hpow : ∀ m, m < 2 ^ m := by
    intro m; induction m with
    | zero => simp
    | succ m' ihm => rw [Nat.pow_succ]; omega
  have := hpow (stageLen k + 2); omega

/-- `stageWord` is injective. -/
theorem stageWord_inj {e₁ e₂ : Nat} (h : stageWord e₁ = stageWord e₂) : e₁ = e₂ := by
  have hl : stageLen e₁ = stageLen e₂ := by simpa [stageWord] using congrArg List.length h
  exact stageLen_strictMono.injective hl

/-- Every polynomial bound is eventually dominated by `2 ^ n`. -/
theorem polyBound_eventually_le_pow2 (pb : PolyBound) :
    ∃ n0 : Nat, ∀ n ≥ n0, pb.eval n ≤ 2 ^ n := by
  have hstep : ∀ d c : Nat, ∃ k : Nat, ∀ n ≥ k, c * (n + 1) ^ d ≤ 2 ^ n := by
    intro d; induction d with
    | zero =>
        intro c; refine ⟨c, fun n hn => ?_⟩
        have hlin : ∀ m, m ≤ 2 ^ m := by
          intro m; induction m with
          | zero => simp
          | succ m' ih => have : 1 ≤ 2 ^ m' := Nat.one_le_pow _ _ (by omega); rw [Nat.pow_succ]; omega
        simpa using le_trans hn (hlin n)
    | succ d' ih =>
        intro c
        rcases ih (2 * c * 2 ^ d') with ⟨k1, hk1⟩
        rcases ih 2 with ⟨k2, hk2⟩
        refine ⟨max (2 * k1 + 2) (max (2 * k2 + 2) 8), fun n hn => ?_⟩
        have hn1 : k1 ≤ n / 2 := by omega
        have hn2 : k2 ≤ n / 2 := by omega
        have h1 : 2 * c * 2 ^ d' * (n / 2 + 1) ^ d' ≤ 2 ^ (n / 2) := hk1 (n / 2) hn1
        have h2 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
        have h3 : (n + 1) ^ d' ≤ 2 ^ d' * (n / 2 + 1) ^ d' := by
          rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h2 _
        have h4 : n / 2 + 1 ≤ 2 ^ (n / 2) := by
          have := hk2 (n / 2) hn2
          have hpow1 : 1 ≤ (n / 2 + 1) ^ d' := Nat.one_le_pow _ _ (Nat.succ_pos _)
          -- Actually use direct `m + 1 ≤ 2 ^ m` for `m ≥ 1`!
          have hlin : ∀ m ≥ 1, m + 1 ≤ 2 ^ m := by
            intro m hm; induction m with
            | zero => omega
            | succ m' ihm =>
                cases m' with
                | zero => simp
                | succ m'' => have := ihm (by omega); rw [Nat.pow_succ]; omega
          exact hlin (n / 2) (by omega)
        have h5 : c * (n + 1) ^ (d' + 1) = c * (n + 1) ^ d' * (n + 1) := by rw [Nat.pow_succ]; ring
        have h6 : 2 ^ (n / 2) * 2 ^ (n / 2) ≤ 2 ^ n := by
          rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
        rw [h5]
        calc c * (n + 1) ^ d' * (n + 1)
            ≤ c * (2 ^ d' * (n / 2 + 1) ^ d') * (2 * (n / 2 + 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul_left _ h3) h2
          _ = (2 * c * 2 ^ d' * (n / 2 + 1) ^ d') * (n / 2 + 1) := by ring
          _ ≤ 2 ^ (n / 2) * 2 ^ (n / 2) := Nat.mul_le_mul h1 h4
          _ ≤ 2 ^ n := h6
  rcases hstep pb.d (2 * pb.c) with ⟨k, hk⟩
  refine ⟨k, fun n hn => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ pb.d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h2 := hk n hn
  simp only [PolyBound.eval]; nlinarith

/-! ## Section 3: Exact `E = DTIME(2^{O(n)})` Separation Barrier and Unconditional `emptyOracle` Separation -/

/-- Any language in `NP ∩ co-NP` reduces via `≤_m^{SN}` to every nontrivial language `B`. -/
theorem snManyOneRed_of_np_inter_conp {A B : Lang} (hAnp : InNP A) (hAconp : InCoNP A)
    {y1 y0 : Word} (hy1 : B y1 = true) (hy0 : B y0 = false) : SNManyOneRed A B := by
  rcases hAnp with ⟨V1, p1, pbT1, pbW1, hof1, hdec1, hiff1⟩
  rcases hAconp with ⟨V0, p0, pbT0, pbW0, hof0, hdec0, hiff0⟩
  let fB : Word → Word := fun z => fstWord (sndWord z)
  let fW : Word → Word := fun z => sndWord (sndWord z)
  let fXW : Word → Word := fun z => pairWord (fstWord z) (fW z)
  have hfW : PolyFn fW := polyFn_comp polyFn_snd polyFn_snd
  have hfXW : PolyFn fXW := polyFn_pair polyFn_fst hfW
  have h1 : InP (fun z => wordToBool (fB z) && V1 (fXW z) &&
      decide ((fW z).length ≤ pbW1.eval (fstWord z).length)) :=
    inP_and (inP_and
      (inP_comp_polyFn ⟨.var 0, PolyBound.const 2, trivial, fun w =>
        ⟨w, 1, evalProg_var_of (f := 4) (by omega) 0 emptyOracle [w], rfl⟩⟩
        (polyFn_comp polyFn_fst polyFn_snd))
      (inP_comp_polyFn ⟨p1, pbT1, hof1, hdec1⟩ hfXW))
      (by simpa [fW] using inP_comp_polyFn (inP_snd_length_le_polyBound pbW1) (polyFn_pair polyFn_fst hfW))
  have h0 : InP (fun z => !(wordToBool (fB z)) && V0 (fXW z) &&
      decide ((fW z).length ≤ pbW0.eval (fstWord z).length)) :=
    inP_and (inP_and
      (inP_not (inP_comp_polyFn ⟨.var 0, PolyBound.const 2, trivial, fun w =>
        ⟨w, 1, evalProg_var_of (f := 4) (by omega) 0 emptyOracle [w], rfl⟩⟩
        (polyFn_comp polyFn_fst polyFn_snd)))
      (inP_comp_polyFn ⟨p0, pbT0, hof0, hdec0⟩ hfXW))
      (by simpa [fW] using inP_comp_polyFn (inP_snd_length_le_polyBound pbW0) (polyFn_pair polyFn_fst hfW))
  let vp : Lang := fun z =>
    (wordToBool (fB z) && V1 (fXW z) && decide ((fW z).length ≤ pbW1.eval (fstWord z).length)) ||
    (!(wordToBool (fB z)) && V0 (fXW z) && decide ((fW z).length ≤ pbW0.eval (fstWord z).length))
  have hvp : InP vp := inP_or h1 h0
  let ofn : Word → Word := fun z => if wordToBool (fB z) then y1 else y0
  have hofn : PolyFn ofn := by
    refine ⟨.ite (.fstE (.sndE (.var 0))) (.const y1) (.const y0),
      PolyBound.const (y1.length + y0.length + 10), ⟨trivial, trivial, trivial⟩, fun z => ?_⟩
    have hc : evalProg 3 (.fstE (.sndE (.var 0))) emptyOracle [z] = some (fB z, 3) := by
      have u := evalProg_unary_of (op := .sndW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)
      simpa [fB, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
    cases hb : wordToBool (fB z)
    · have hi := evalProg_ite_of (f := 2 * (y1.length + y0.length + 10)) (t := .const y1) hc
        (by simpa [hb] using evalProg_const_of (w := y0) (f := y0.length + 2) (by omega) emptyOracle [z])
        (by omega)
      exact ⟨_, by simpa [ofn, hb, PolyBound.eval_const] using hi⟩
    · have hi := evalProg_ite_of (f := 2 * (y1.length + y0.length + 10)) (f' := .const y0) hc
        (by simpa [hb] using evalProg_const_of (w := y1) (f := y1.length + 2) (by omega) emptyOracle [z])
        (by omega)
      exact ⟨_, by simpa [ofn, hb, PolyBound.eval_const] using hi⟩
  let pbW : PolyBound := (pbW1.add pbW0).add (PolyBound.const 4)
  refine ⟨vp, ofn, pbW, hvp, hofn, ?_, ?_⟩
  · intro x; cases hAx : A x
    · have hcx : compLang A x = true := by simp [compLang, hAx]
      rcases (hiff0 x).mp hcx with ⟨w0, hw0, hV0⟩
      have ha1 := pbW1.le_add pbW0 x.length; have ha2 := (pbW1.add pbW0).le_add (PolyBound.const 4) x.length
      simp only [PolyBound.eval_const] at ha2
      refine ⟨pairWord [] w0, by rw [pairWord_length]; simp only [List.length_nil]; dsimp only [pbW]; omega, ?_⟩
      simp [vp, fB, fW, fXW, wordToBool, hV0, hw0]
    · rcases (hiff1 x).mp hAx with ⟨w1, hw1, hV1⟩
      have ha1 := pbW1.le_add pbW0 x.length; have ha2 := (pbW1.add pbW0).le_add (PolyBound.const 4) x.length
      simp only [PolyBound.eval_const] at ha2
      refine ⟨pairWord [true] w1,
        by rw [pairWord_length]; simp only [List.length_singleton]; dsimp only [pbW]; omega, ?_⟩
      simp [vp, fB, fW, fXW, wordToBool, hV1, hw1]
  · intro x w _ hok
    simp only [vp, fB, fW, fXW, fstWord_pairWord, sndWord_pairWord, Bool.or_eq_true, Bool.and_eq_true,
      Bool.not_eq_true', decide_eq_true_eq] at hok
    rcases hok with ⟨⟨hb, hV1⟩, hw1⟩ | ⟨⟨hb, hV0⟩, hw0⟩
    · have hAx : A x = true := (hiff1 x).mpr ⟨sndWord w, hw1, hV1⟩
      simp [ofn, fB, hb, hAx, hy1]
    · have hcx : compLang A x = true := (hiff0 x).mpr ⟨sndWord w, hw0, hV0⟩
      have hAx : A x = false := by simpa [compLang] using hcx
      simp [ofn, fB, hb, hAx, hy0]

/-- **Exact `E = DTIME(2^{O(n)})` Separation Barrier**: a nontrivial `≤_m^{SN}` separation inside
`E = DTIME(2^{O(n)})` exists if and only if `E ⊄ NP ∩ co-NP`. -/
theorem e_nontrivial_sn_sep_iff_e_not_subset_np_inter_conp :
    (∃ A B : Lang, InE A ∧ InE B ∧ (∃ y1, B y1 = true) ∧ (∃ y0, B y0 = false) ∧
      ¬ SNManyOneRed A B) ↔ ¬ (∀ L, InE L → InNP L ∧ InCoNP L) := by
  constructor
  · rintro ⟨A, B, hAE, _, ⟨y1, hy1⟩, ⟨y0, hy0⟩, hno⟩ hall
    exact hno (snManyOneRed_of_np_inter_conp (hall A hAE).1 (hall A hAE).2 hy1 hy0)
  · intro hnot
    have hex : ∃ A, InE A ∧ ¬ (InNP A ∧ InCoNP A) := by
      by_contra hall; apply hnot; intro L hL
      by_contra hbad; exact hall ⟨L, hL, hbad⟩
    rcases hex with ⟨A, hAE, hAno⟩
    let B : Lang := fun w => w == [true]
    have hBinP : InP B := ⟨.eqWord (.var 0) (.const [true]), PolyBound.linear 4, ⟨trivial, trivial⟩,
      fun w => ⟨[w == [true]], _, evalProg_binary_of (op := .eqWord) (f := (PolyBound.linear 4).eval w.length)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [w])
        (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle [w])
        (by simp [binOpCost, PolyBound.eval_linear]),
        by cases h : (w == [true]) <;> simp [B, wordToBool, h]⟩⟩
    refine ⟨A, B, hAE, inP_subset_inE hBinP, ⟨[true], by simp [B]⟩, ⟨[], by simp [B]⟩, fun hred => ?_⟩
    exact hAno ⟨np_closed_snManyOne hred (inP_subset_inNP_and_inCoNP hBinP).1,
      conp_closed_snManyOne hred (inP_subset_inNP_and_inCoNP hBinP).2⟩

/-- Unconditional `InE` separation with `B = emptyOracle`: `emptyOracle^c ≤_{1-tt}^p emptyOracle`
while `¬ (emptyOracle^c ≤_m^{SN} emptyOracle)`. -/
theorem long82_E_empty_sep :
    InE (compLang emptyOracle) ∧ InE emptyOracle ∧
    PolyBttRed 1 (compLang emptyOracle) emptyOracle ∧
    ¬ SNManyOneRed (compLang emptyOracle) emptyOracle := by
  refine ⟨inP_subset_inE (inP_not (inP_const false)), inP_subset_inE (inP_const false),
    polyBtt1_comp emptyOracle, ?_⟩
  rintro ⟨vp, ofn, pb, _, _, htot, hcon⟩
  rcases htot [] with ⟨w, hw, hv⟩
  have h := hcon [] w hw hv
  simp [compLang, emptyOracle] at h

/-! ## Section 4: Sharpness Theorems and Kernel-Checked `decide` Witnesses -/

/-- **Plain `NP`-Oracle Non-Transitivity Sharpness**: `InNPOracle` is transitive over `∅` if and
only if `NP = co-NP` (contrasting with the unconditional transitivity of `≤_T^{SN}`). -/
theorem np_oracle_transitivity_iff_np_eq_conp :
    (∀ A B, InNPOracle B A → InNP B → InNP A) ↔ (∀ L, InNP L ↔ InCoNP L) := by
  constructor
  · intro htr L
    constructor
    · intro hL; exact htr (compLang L) L (inPOracle_subset_inNPOracle (inPOracle_not (inPOracle_self L))) hL
    · intro hco
      have hnot : InPOracle (compLang L) (compLang (compLang L)) :=
        inPOracle_not (inPOracle_self (compLang L))
      rw [PNP.Long82SNReducibilityCore.compLang_compLang] at hnot
      exact htr L (compLang L) (inPOracle_subset_inNPOracle hnot) hco
  · intro heq A B hAB hB
    exact (inNP_iff_inNPOracle_empty A).mpr
      (inNPOracle_trans_of_sn hAB ((inNP_iff_inNPOracle_empty B).mp hB)
        ((inCoNP_iff_inCoNPOracle_empty B).mp ((heq B).mp hB)))

/-- Weak multi-valued many-one reducibility dropping `SN` consistency across valid paths. -/
def WeakMVManyOneRed (A B : Lang) : Prop :=
  ∃ (validPred : Lang) (outFn : Word → Word) (pbWit : PolyBound),
    InP validPred ∧ PolyFn outFn ∧
    ∀ x : Word, ∃ w : Word, w.length ≤ pbWit.eval x.length ∧
      validPred (pairWord x w) = true ∧ A x = B (outFn (pairWord x w))

/-- **Consistency-Drop Sharpness**: without `SN` consistency across valid paths, the 2-path
oracle-free generator outputting `{[], [true]}` reduces every language to `fun w => w == [true]`. -/
theorem inconsistent_mv_reducer_trivializes (A : Lang) :
    WeakMVManyOneRed A (fun w => w == [true]) := by
  refine ⟨fun _ => true, sndWord, PolyBound.const 1, inP_const true, polyFn_snd, fun x => ?_⟩
  cases hAx : A x
  · exact ⟨[], by simp [PolyBound.eval_const], rfl, by simp⟩
  · exact ⟨[true], by simp [PolyBound.eval_const], rfl, by simp⟩

/-- Kernel-checked `decide` witness 1: finite-domain 3-valued `SN` machine composition on `Fin 3`
preserves totality and exact consistency. -/
theorem finite_sn_turing_transitivity_witness :
    let mBC : Fin 3 → Fin 2 → SNOutcome :=
      fun b w => match b.val, w.val with
        | 0, 0 => .accept | 1, 1 => .reject | 2, 0 => .accept | _, _ => .unknown
    let mAB : Fin 3 → (Fin 3 → Bool) → Fin 2 → SNOutcome :=
      fun a B w => if w.val == 0 then (if B a then .accept else .reject) else .unknown
    let B : Fin 3 → Bool := fun b => b.val != 1
    let A : Fin 3 → Bool := B
    (∀ b : Fin 3, ∃ w : Fin 2, mBC b w ≠ .unknown) ∧
    (∀ b : Fin 3, ∀ w : Fin 2,
      (mBC b w = .accept → B b = true) ∧ (mBC b w = .reject → B b = false)) ∧
    (∀ a : Fin 3, ∃ w : Fin 2, mAB a B w ≠ .unknown ∧
      (mAB a B w = .accept → A a = true) ∧ (mAB a B w = .reject → A a = false)) := by
  decide

/-- Kernel-checked `decide` witness 2: concrete `n = 3` (`Fin 8`) stage refutation of a total
2-path `≤_m^{SN}` candidate mapping stage point `x = 7` to `{2, 5}`: setting `B(7) := B(2)`
refutes `B^c(7) = B(out(7, w*))` on the first valid path. -/
theorem finite_n3_manyOne_stage_refutation_witness :
    let B : Fin 8 → Bool := fun i => i.val == 2 || i.val == 7
    let out7 : Fin 2 → Fin 8 := fun w => if w.val == 0 then ⟨2, by decide⟩ else ⟨5, by decide⟩
    (!B ⟨7, by decide⟩ ≠ B (out7 ⟨0, by decide⟩)) ∧
    (∃ y1 : Fin 8, B y1 = true) ∧ (∃ y0 : Fin 8, B y0 = false) := by
  decide

/-- Kernel-checked `decide` witness 3: concrete `k = 2` vs `k + 1 = 3` unqueried-slice XOR flip
witness over `Fin 3`: queries `[0, 2]` miss slice `j* = 1`, and flipping slice `1` inverts the
3-way XOR without altering either queried bit. -/
theorem finite_k2_unqueried_slice_xor_witness :
    let qs : List (Fin 3) := [⟨0, by decide⟩, ⟨2, by decide⟩]
    let B0 : Fin 3 → Bool := fun _ => false
    let B1 : Fin 3 → Bool := fun j => j.val == 1
    qs.length ≤ 2 ∧
    (⟨1, by decide⟩ ∉ qs) ∧
    (qs.map B0 = qs.map B1) ∧
    ((B0 ⟨0, by decide⟩ ^^ B0 ⟨1, by decide⟩ ^^ B0 ⟨2, by decide⟩) ≠
     (B1 ⟨0, by decide⟩ ^^ B1 ⟨1, by decide⟩ ^^ B1 ⟨2, by decide⟩)) := by
  decide

end PNP.Long82ExpSeparationsAndSharpnessTheorem
