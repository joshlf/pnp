/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Long82ExpSeparationsAndSharpnessTheorem

/-!
# Long (1982) Stage-History Diagonalization Engine & `≤_m^{SN} ⊊ ≤_{1-tt}^p` Separations

This module implements the unified oracle-free stage-history diagonalization engine (`runHistProg`)
for Timothy J. Long, *"Strong nondeterministic polynomial-time reducibilities"*,
*Theoretical Computer Science* **21**(1):1–25 (October 1982),
`doi:10.1016/0304-3975(82)90085-8`, and proves Flagship Theorem 3A together with the deterministic
and conditional `InE` separations:

1. **Section 1 — Unified Stage-History Diagonalization Engine:** Implements an oracle-free
   stage-history runner `runHistProg` parameterized by any stage-step program `stepProg`,
   supporting both single-exponential (`InE`) and doubly-exponential (`InEEXP`) diagonalizations.
2. **Section 2 — Flagship Theorem 3A (Strict `≤_m^{SN} ⊊ ≤_{1-tt}^p` and `InE` Separations):**
   - Unconditional strict `≤_m^{SN} ⊊ ≤_{1-tt}^p` separation on a nontrivial infinite/co-infinite
     language `bDiag ∈ InEEXP = DTIME(2^{2^{O(n)}})` (`long82_EEXP_sn_manyOne_strict_lt_1tt`).
   - Unconditional deterministic `≤_m^p ⊊ ≤_{1-tt}^p` separation on a nontrivial
     infinite/co-infinite language `bDetDiag ∈ InE = DTIME(2^{O(n)})`
     (`long82_E_det_manyOne_strict_lt_1tt`), yielding a conditional `InE` strong nondeterministic
     separation under `P = NP` (`long82_E_sn_sep_under_p_eq_np`).
-/

set_option autoImplicit false

namespace PNP.Long82ExpSeparationCore

open PNP.Long82SNReducibilityCore
open PNP.Long82CollapseAndCompletenessCore
open PNP.Long82ExpSeparationsAndSharpnessTheorem

/-! ## Section 1: Stage-History Evaluation & Unified Diagonalization Engine -/

/-- Loop step-fuel arithmetic helper: `a + 1 ≤ b` implies `a + n * b + 1 ≤ (n + 1) * b`. -/
theorem add_step_le {n a b : Nat} (h : a + 1 ≤ b) :
    a + n * b + 1 ≤ (n + 1) * b := by
  have : (n + 1) * b = n * b + b := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Evaluation bound for `isPairProg e` given an evaluation of `e`. -/
theorem evalProg_isPair_of {f₁ s : Nat} {e : OracleProg} {B : Oracle} {env : List Word}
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

/-- Base predicate outside diagonalized keys: `true` on `false :: false :: _`, `false` elsewhere. -/
def baseDiagVal : Word → Bool
  | false :: false :: _ => true
  | _ => false

/-- History lookup returning the recorded bit for `w` if present. -/
def lookupStageHist (h : List (Word × Bool)) (w : Word) : Option Bool :=
  match h with
  | [] => none
  | (s, b) :: rest => if s == w then some b else lookupStageHist rest w

/-- Encode a stage history as a word list of `(key, [bit])` pairs. -/
def encStageHist (h : List (Word × Bool)) : Word :=
  encodeWordList (h.map fun p => pairWord p.1 [p.2])

/-- Evaluate word `y` against stage history `h`, falling back to `baseDiagVal y`. -/
def evalHist (h : List (Word × Bool)) (y : Word) : Bool :=
  match lookupStageHist h y with
  | some b => b
  | none => baseDiagVal y

/-- Oracle-free program checking `baseDiagVal (var 0)`. -/
def baseDiagProg : OracleProg :=
  .ite (.eqWord (.var 0) (.const [])) (.const [])
    (.ite (.var 0) (.const [])
      (.ite (.eqWord (.unary .tailW (.var 0)) (.const [])) (.const [])
        (.ite (.unary .tailW (.var 0)) (.const []) (.const [true]))))

/-- `baseDiagProg` is oracle-free. -/
theorem baseDiagProg_oracleFree : OracleFree baseDiagProg := by
  simp [baseDiagProg, OracleFree]

/-- Evaluation bound for `baseDiagProg`. -/
theorem evalProg_baseDiag (w : Word) (env : List Word) :
    ∃ s, s ≤ 4 * w.length + 30 ∧
      evalProg (4 * w.length + 30) baseDiagProg emptyOracle (w :: env) =
        some (if baseDiagVal w then [true] else [], s) := by
  have hv0 : evalProg 1 (.var 0) emptyOracle (w :: env) = some (w, 1) := by
    simpa using evalProg_var_of (f := 1) (by omega) 0 emptyOracle (w :: env)
  have heq0 := evalProg_binary_of (op := .eqWord) (f := w.length + 8) hv0
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle (w :: env)) (by simp [binOpCost])
  match w with
  | [] =>
      have hi := evalProg_ite_of (f := 30)
        (f' := .ite (.var 0) (.const [])
          (.ite (.eqWord (.unary .tailW (.var 0)) (.const [])) (.const [])
            (.ite (.unary .tailW (.var 0)) (.const []) (.const [true]))))
        heq0
        (by simpa [evalBinOp, wordToBool] using
          evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle ([] :: env))
        (by simp)
      exact ⟨_, (evalProg_steps_le_fuel hi).2, by simpa [baseDiagProg, baseDiagVal] using hi⟩
  | true :: r1 =>
      have hi2 := evalProg_ite_of (f := 6)
        (f' := .ite (.eqWord (.unary .tailW (.var 0)) (.const [])) (.const [])
          (.ite (.unary .tailW (.var 0)) (.const []) (.const [true])))
        hv0
        (by simpa [wordToBool] using
          evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle ((true :: r1) :: env))
        (by omega)
      have hi1 := evalProg_ite_of (f := 4 * (true :: r1).length + 30) (t := .const [])
        heq0 (by simpa [evalBinOp, wordToBool] using hi2) (by simp; omega)
      exact ⟨_, (evalProg_steps_le_fuel hi1).2, by simpa [baseDiagProg, baseDiagVal] using hi1⟩
  | [false] =>
      have htl : evalProg 2 (.unary .tailW (.var 0)) emptyOracle ([false] :: env) = some ([], 2) := by
        simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2) hv0 (by omega)
      have heq1 := evalProg_binary_of (op := .eqWord) (f := 8) htl
        (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle ([false] :: env))
        (by simp [binOpCost])
      have hi3 := evalProg_ite_of (f := 14)
        (f' := .ite (.unary .tailW (.var 0)) (.const []) (.const [true]))
        heq1
        (by simpa [evalBinOp, wordToBool] using
          evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle ([false] :: env))
        (by omega)
      have hi2 := evalProg_ite_of (f := 18) (t := .const []) hv0
        (by simpa [wordToBool] using hi3) (by omega)
      have hi1 := evalProg_ite_of (f := 34) (t := .const []) heq0
        (by simpa [evalBinOp, wordToBool] using hi2) (by simp)
      exact ⟨_, (evalProg_steps_le_fuel hi1).2, by simpa [baseDiagProg, baseDiagVal] using hi1⟩
  | false :: b2 :: r2 =>
      have htl : evalProg 2 (.unary .tailW (.var 0)) emptyOracle ((false :: b2 :: r2) :: env) =
          some (b2 :: r2, 2) := by
        simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2) hv0 (by omega)
      have heq1 := evalProg_binary_of (op := .eqWord) (f := r2.length + 10) htl
        (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle ((false :: b2 :: r2) :: env))
        (by simp [binOpCost])
      have hi4 : ∃ s4, evalProg 6 (.ite (.unary .tailW (.var 0)) (.const []) (.const [true]))
          emptyOracle ((false :: b2 :: r2) :: env) = some (if b2 then [] else [true], s4) := by
        cases b2
        · exact ⟨_, evalProg_ite_of (f := 6) (t := .const []) htl
            (by simpa [wordToBool] using
              evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle _) (by omega)⟩
        · exact ⟨_, evalProg_ite_of (f := 6) (f' := .const [true]) htl
            (by simpa [wordToBool] using
              evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle _) (by omega)⟩
      rcases hi4 with ⟨_, h4⟩
      have hi3 := evalProg_ite_of (f := r2.length + 20) (t := .const []) heq1
        (by simpa [evalBinOp, wordToBool] using h4) (by omega)
      have hi2 := evalProg_ite_of (f := r2.length + 24) (t := .const []) hv0
        (by simpa [wordToBool] using hi3) (by omega)
      have hi1 := evalProg_ite_of (f := 4 * (false :: b2 :: r2).length + 30) (t := .const [])
        heq0 (by simpa [evalBinOp, wordToBool] using hi2) (by simp; omega)
      exact ⟨_, (evalProg_steps_le_fuel hi1).2,
        by cases b2 <;> simpa [baseDiagProg, baseDiagVal] using hi1⟩

/-- Oracle-free program looking up `fst (var 0)` in encoded history `snd (var 0)`, returning
`[true, b]` on hit or `[]` on miss. -/
def lookupHistProg : OracleProg :=
  .sndE (.loopBits (.sndE (.var 0)) (.pairE (.sndE (.var 0)) (.const []))
    (.ite (.sndE (.var 1)) (.var 1)
      (.letE (.fstE (.var 1))
        (.ite (isPairProg (.var 0))
          (.ite (.eqWord (.fstE (.fstE (.var 0))) (.fstE (.var 3)))
            (.pairE (.sndE (.var 0)) (.unary (.consBit true) (.sndE (.fstE (.var 0)))))
            (.pairE (.sndE (.var 0)) (.const [])))
          (.var 2)))))

/-- `lookupHistProg` is oracle-free. -/
theorem lookupHistProg_oracleFree : OracleFree lookupHistProg := by
  simp [lookupHistProg, isPairProg, OracleFree]

/-- Evaluation bound for `lookupHistProg`. -/
theorem evalProg_lookupHist (h : List (Word × Bool)) (y : Word) (env : List Word) :
    let L := (encStageHist h).length
    let F := (L + 1) * (12 * (L + y.length) + 70)
    ∃ s, s ≤ F ∧
      evalProg F lookupHistProg emptyOracle (pairWord y (encStageHist h) :: env) =
        some (match lookupStageHist h y with | none => [] | some b => [true, b], s) := by
  intro L F
  have hdone : ∀ (xs rem : Word) (b : Bool),
      ∃ s, s ≤ xs.length * 8 ∧
        evalLoop (xs.length * 8) xs (pairWord rem [true, b])
          (.ite (.sndE (.var 1)) (.var 1)
            (.letE (.fstE (.var 1))
              (.ite (isPairProg (.var 0))
                (.ite (.eqWord (.fstE (.fstE (.var 0))) (.fstE (.var 3)))
                  (.pairE (.sndE (.var 0)) (.unary (.consBit true) (.sndE (.fstE (.var 0)))))
                  (.pairE (.sndE (.var 0)) (.const [])))
                (.var 2))))
          emptyOracle (pairWord y (encStageHist h) :: env) = some (pairWord rem [true, b], s) := by
    intro xs rem b; induction xs with
    | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
    | cons c cs ih =>
        let e1 := [c] :: pairWord rem [true, b] :: pairWord y (encStageHist h) :: env
        have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle e1 = some ([true, b], 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hst := evalProg_ite_of (f := 6)
          (f' := .letE (.fstE (.var 1))
            (.ite (isPairProg (.var 0))
              (.ite (.eqWord (.fstE (.fstE (.var 0))) (.fstE (.var 3)))
                (.pairE (.sndE (.var 0)) (.unary (.consBit true) (.sndE (.fstE (.var 0)))))
                (.pairE (.sndE (.var 0)) (.const [])))
              (.var 2)))
          hsnd
          (by simpa [wordToBool, e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1)
          (by omega)
        rcases ih with ⟨s2, _, he2⟩
        have hres := evalLoop_cons_of (f := (cs.length + 1) * 8) hst he2 (by omega)
        exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, hres⟩
  have hloop : ∀ (xs : Word) (rem : List (Word × Bool)),
      (encStageHist rem).length ≤ L → (encStageHist rem).length ≤ xs.length →
      ∃ rem' s, s ≤ xs.length * (12 * (L + y.length) + 60) ∧
        evalLoop (xs.length * (12 * (L + y.length) + 60)) xs (pairWord (encStageHist rem) [])
          (.ite (.sndE (.var 1)) (.var 1)
            (.letE (.fstE (.var 1))
              (.ite (isPairProg (.var 0))
                (.ite (.eqWord (.fstE (.fstE (.var 0))) (.fstE (.var 3)))
                  (.pairE (.sndE (.var 0)) (.unary (.consBit true) (.sndE (.fstE (.var 0)))))
                  (.pairE (.sndE (.var 0)) (.const [])))
                (.var 2))))
          emptyOracle (pairWord y (encStageHist h) :: env) =
          some (pairWord rem'
            (match lookupStageHist rem y with | none => [] | some b => [true, b]), s) := by
    intro xs; induction xs with
    | nil =>
        intro rem _ hle
        cases rem with
        | nil => exact ⟨[], 0, by simp, by simp [evalLoop, lookupStageHist, encStageHist]⟩
        | cons p ps => simp [encStageHist, pairWord_length] at hle
    | cons c cs ih =>
        intro rem hL hle
        let e1 := [c] :: pairWord (encStageHist rem) [] :: pairWord y (encStageHist h) :: env
        have hsnd : evalProg 2 (.sndE (.var 1)) emptyOracle e1 = some ([], 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        have hfst : evalProg 2 (.fstE (.var 1)) emptyOracle e1 = some (encStageHist rem, 2) := by
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
        let e2 := encStageHist rem :: e1
        have hv0 : evalProg 1 (.var 0) emptyOracle e2 = some (encStageHist rem, 1) := by
          simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
        rcases evalProg_isPair_of hv0 with ⟨_, _, hisp⟩
        cases rem with
        | nil =>
            have hbf : (pairWord (fstWord []) (sndWord []) == []) = false := by decide
            have hite := evalProg_ite_of (f := 30)
              (t := .ite (.eqWord (.fstE (.fstE (.var 0))) (.fstE (.var 3)))
                (.pairE (.sndE (.var 0)) (.unary (.consBit true) (.sndE (.fstE (.var 0)))))
                (.pairE (.sndE (.var 0)) (.const [])))
              (by simpa [encStageHist] using hisp)
              (by simpa [wordToBool, hbf, e2, e1, encStageHist] using
                evalProg_var_of (f := 1) (by omega) 2 emptyOracle e2)
              (by omega)
            have hlet := evalProg_letE_of (f := 36) hfst hite (by omega)
            have hst := evalProg_ite_of (f := 42) (t := .var 1) hsnd
              (by simpa [wordToBool] using hlet) (by omega)
            rcases ih [] (by simp [encStageHist]) (by simp [encStageHist])
              with ⟨rem', s2, _, he2⟩
            have hres := evalLoop_cons_of (f := (cs.length + 1) * (12 * (L + y.length) + 60))
              hst he2 (add_step_le (by omega))
            exact ⟨rem', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
              by simpa [List.length_cons, lookupStageHist] using hres⟩
        | cons p ps =>
            rcases p with ⟨sw, sb⟩
            have hcons_len : (encStageHist ((sw, sb) :: ps)).length =
                2 * (2 * sw.length + 2) + (encStageHist ps).length + 1 := by
              simp only [encStageHist, List.map_cons, encodeWordList, pairWord_length,
                List.length_singleton]
            have hsw_le : sw.length ≤ L := by omega
            have hps_le : (encStageHist ps).length ≤ L := by omega
            have hps_lt : (encStageHist ps).length < (encStageHist ((sw, sb) :: ps)).length := by
              omega
            have hbt : (pairWord (fstWord (encStageHist ((sw, sb) :: ps)))
                (sndWord (encStageHist ((sw, sb) :: ps))) ==
                encStageHist ((sw, sb) :: ps)) = true := by
              simp [encStageHist]
            have hswE : evalProg 3 (.fstE (.fstE (.var 0))) emptyOracle e2 = some (sw, 3) := by
              have u := evalProg_unary_of (op := .fstW) (f := 2) hv0 (by omega)
              simpa [evalUnaryOp, encStageHist, encodeWordList] using
                evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
            have hsbE : evalProg 3 (.sndE (.fstE (.var 0))) emptyOracle e2 = some ([sb], 3) := by
              have u := evalProg_unary_of (op := .fstW) (f := 2) hv0 (by omega)
              simpa [evalUnaryOp, encStageHist, encodeWordList] using
                evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
            have hpsE : evalProg 2 (.sndE (.var 0)) emptyOracle e2 =
                some (encStageHist ps, 2) := by
              simpa [evalUnaryOp, encStageHist, encodeWordList] using
                evalProg_unary_of (op := .sndW) (f := 2) hv0 (by omega)
            have hyE : evalProg 2 (.fstE (.var 3)) emptyOracle e2 = some (y, 2) := by
              simpa [e2, e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e2) (by omega)
            have heqY := evalProg_binary_of (op := .eqWord) (f := L + y.length + 10) hswE hyE
              (by simp [binOpCost])
            cases hcmp : (sw == y) with
            | true =>
                have hcb := evalProg_unary_of (op := .consBit true) (f := 4) hsbE (by omega)
                have hpr := evalProg_binary_of (op := .pairW) (f := 2 * L + 14) hpsE hcb
                  (by simp [binOpCost, evalUnaryOp]; omega)
                have hi2 := evalProg_ite_of (f := 3 * L + y.length + 28)
                  (f' := .pairE (.sndE (.var 0)) (.const []))
                  heqY (by simpa [evalBinOp, wordToBool, hcmp, evalUnaryOp] using hpr) (by omega)
                have hi1 := evalProg_ite_of (f := 10 * L + y.length + 50) (f' := .var 2)
                  hisp (by simpa [wordToBool, hbt] using hi2) (by omega)
                have hlet := evalProg_letE_of (f := 10 * L + y.length + 54) hfst hi1 (by omega)
                have hst := evalProg_ite_of (f := 10 * L + y.length + 58) (t := .var 1)
                  hsnd (by simpa [wordToBool] using hlet) (by omega)
                rcases hdone cs (encStageHist ps) sb with ⟨s2, _, he2⟩
                have he2' := evalLoop_mono (f₂ := cs.length * (12 * (L + y.length) + 60))
                  (Nat.mul_le_mul_left _ (by omega)) he2
                have hres := evalLoop_cons_of (f := (cs.length + 1) * (12 * (L + y.length) + 60))
                  hst he2' (add_step_le (by omega))
                exact ⟨encStageHist ps, _,
                  by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                  by simpa [List.length_cons, lookupStageHist, hcmp] using hres⟩
            | false =>
                have hpr := evalProg_binary_of (op := .pairW) (f := 2 * L + 10) hpsE
                  (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e2)
                  (by simp [binOpCost]; omega)
                have hi2 := evalProg_ite_of (f := 3 * L + y.length + 24)
                  (t := .pairE (.sndE (.var 0))
                    (.unary (.consBit true) (.sndE (.fstE (.var 0)))))
                  heqY (by simpa [evalBinOp, wordToBool, hcmp] using hpr) (by omega)
                have hi1 := evalProg_ite_of (f := 10 * L + y.length + 46) (f' := .var 2)
                  hisp (by simpa [wordToBool, hbt] using hi2) (by omega)
                have hlet := evalProg_letE_of (f := 10 * L + y.length + 50) hfst hi1 (by omega)
                have hst := evalProg_ite_of (f := 10 * L + y.length + 54) (t := .var 1)
                  hsnd (by simpa [wordToBool] using hlet) (by omega)
                rcases ih ps hps_le (by simp at hle; omega) with ⟨rem', s2, _, he2⟩
                have hres := evalLoop_cons_of (f := (cs.length + 1) * (12 * (L + y.length) + 60))
                  hst he2 (add_step_le (by omega))
                exact ⟨rem', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                  by simpa [List.length_cons, lookupStageHist, hcmp] using hres⟩
  have hsnd0 : evalProg 2 (.sndE (.var 0)) emptyOracle (pairWord y (encStageHist h) :: env) =
      some (encStageHist h, 2) := by
    simpa [evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle (pairWord y (encStageHist h) :: env))
      (by omega)
  have hinit := evalProg_binary_of (op := .pairW) (f := 2 * L + 10) hsnd0
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle
      (pairWord y (encStageHist h) :: env))
    (by simp [binOpCost]; dsimp only [L]; omega)
  rcases hloop (encStageHist h) h (le_refl _) (le_refl _) with ⟨rem', sL, _, hL⟩
  have hlb := evalProg_loopBits_of (f := L * (12 * (L + y.length) + 60) + 2 * L + 16)
    hsnd0 (by simpa [evalBinOp] using hinit) hL (by dsimp only [L]; omega)
  have hres := evalProg_unary_of (op := .sndW) (f := F) hlb (by dsimp only [F, L]; nlinarith)
  exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [lookupHistProg, evalUnaryOp] using hres⟩

/-- Oracle-free program evaluating `evalHist h y` on `pairWord y (encStageHist h)` at `var 0`,
returning the canonical 1-bit word `[evalHist h y]`. -/
def evalHistProg : OracleProg :=
  .letE (clampVars 1 lookupHistProg)
    (.ite (.var 0)
      (.unary .tailW (.var 0))
      (.ite (.letE (.fstE (.var 1)) (clampVars 1 baseDiagProg))
        (.const [true]) (.const [false])))

/-- `evalHistProg` is oracle-free. -/
theorem evalHistProg_oracleFree : OracleFree evalHistProg := by
  simp only [evalHistProg, OracleFree, clampVars_oracleFree _ _ lookupHistProg_oracleFree,
    clampVars_oracleFree _ _ baseDiagProg_oracleFree, and_self]

/-- Evaluation bound for `evalHistProg`. -/
theorem evalProg_evalHist (h : List (Word × Bool)) (y : Word) (env : List Word) :
    let L := (encStageHist h).length
    let F := (L + 1) * (12 * (L + y.length) + 70) + 4 * y.length + 60
    ∃ s, s ≤ F ∧
      evalProg F evalHistProg emptyOracle (pairWord y (encStageHist h) :: env) =
        some ([evalHist h y], s) := by
  intro L F
  rcases evalProg_lookupHist h y [] with ⟨sL, _, hL⟩
  have hL' : evalProg ((L + 1) * (12 * (L + y.length) + 70)) (clampVars 1 lookupHistProg)
      emptyOracle (pairWord y (encStageHist h) :: env) =
      some (match lookupStageHist h y with | none => [] | some b => [true, b], sL) := by
    rw [evalProg_clamp1_cons]; exact hL
  cases hlk : lookupStageHist h y with
  | some b =>
      rw [hlk] at hL'; dsimp only at hL'
      let e1 := [true, b] :: pairWord y (encStageHist h) :: env
      have hv0 : evalProg 1 (.var 0) emptyOracle e1 = some ([true, b], 1) := by
        simpa [e1] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e1
      have htl := evalProg_unary_of (op := .tailW) (f := 2) hv0 (by omega)
      have hite := evalProg_ite_of (f := 6)
        (f' := .ite (.letE (.fstE (.var 1)) (clampVars 1 baseDiagProg))
          (.const [true]) (.const [false]))
        hv0 (by simpa [wordToBool, evalUnaryOp] using htl) (by omega)
      have hres := evalProg_letE_of (f := F) hL' hite (by dsimp only [F, L]; omega)
      exact ⟨_, (evalProg_steps_le_fuel hres).2,
        by simpa [evalHistProg, evalHist, hlk] using hres⟩
  | none =>
      rw [hlk] at hL'; dsimp only at hL'
      let e1 := [] :: pairWord y (encStageHist h) :: env
      have hv0 : evalProg 1 (.var 0) emptyOracle e1 = some ([], 1) := by
        simpa [e1] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e1
      have hfst : evalProg 2 (.fstE (.var 1)) emptyOracle e1 = some (y, 2) := by
        simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
          (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
      rcases evalProg_baseDiag y [] with ⟨sB, _, hB⟩
      have hB' : evalProg (4 * y.length + 30) (clampVars 1 baseDiagProg) emptyOracle (y :: e1) =
          some (if baseDiagVal y then [true] else [], sB) := by
        rw [evalProg_clamp1_cons]; exact hB
      have hletB := evalProg_letE_of (f := 4 * y.length + 36) hfst hB' (by omega)
      have hiB : ∃ sI, evalProg (4 * y.length + 44)
          (.ite (.letE (.fstE (.var 1)) (clampVars 1 baseDiagProg)) (.const [true]) (.const [false]))
          emptyOracle e1 = some ([baseDiagVal y], sI) := by
        cases hbv : baseDiagVal y
        · exact ⟨_, evalProg_ite_of (f := 4 * y.length + 44) (t := .const [true])
            (by simpa [hbv] using hletB)
            (by simpa [wordToBool] using
              evalProg_const_of (w := [false]) (f := 2) (by simp) emptyOracle e1)
            (by omega)⟩
        · exact ⟨_, evalProg_ite_of (f := 4 * y.length + 44) (f' := .const [false])
            (by simpa [hbv] using hletB)
            (by simpa [wordToBool] using
              evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e1)
            (by omega)⟩
      rcases hiB with ⟨_, hI⟩
      have hite := evalProg_ite_of (f := 4 * y.length + 50) (t := .unary .tailW (.var 0))
        hv0 (by simpa [wordToBool] using hI) (by omega)
      have hres := evalProg_letE_of (f := F) hL' hite (by dsimp only [F, L]; omega)
      exact ⟨_, (evalProg_steps_le_fuel hres).2,
        by simpa [evalHistProg, evalHist, hlk] using hres⟩

private theorem evalLoop_drop (a b : Word) (env : List Word) :
    ∃ s, s ≤ a.length * 4 ∧
      evalLoop (a.length * 4) a b (.unary .tailW (.var 1)) emptyOracle env =
        some (b.drop a.length, s) := by
  induction a generalizing b with
  | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
  | cons c cs ih =>
      let e1 := [c] :: b :: env
      have hv1 : evalProg 1 (.var 1) emptyOracle e1 = some (b, 1) := by
        simpa [e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1
      have htl := evalProg_unary_of (op := .tailW) (f := 2) hv1 (by omega)
      rcases ih b.tail with ⟨s2, _, he2⟩
      have hres := evalLoop_cons_of (f := (cs.length + 1) * 4)
        (by simpa [evalUnaryOp] using htl) he2 (by omega)
      have hdrop : b.drop (cs.length + 1) = b.tail.drop cs.length := by
        cases b <;> simp
      exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
        by simpa only [List.length_cons, hdrop] using hres⟩

/-- Pure stage history generated by a generic stage-step function `stepFn`. -/
def genHist (stepFn : Word → Word → Nat → List (Word × Bool) → Word × Bool) :
    Nat → List (Word × Bool)
  | 0 => []
  | e + 1 =>
      let h := genHist stepFn e
      stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) h :: h

/-- Fuel-bounded search for the first stage index `e` with `n < stageLen e`. -/
def stopStageAux (n : Nat) : Nat → Nat → Nat
  | 0, e => e
  | fuel + 1, e => if n < stageLen e then e else stopStageAux n fuel (e + 1)

/-- First stage index `e` whose stage length strictly exceeds `n`. -/
def stopStage (n : Nat) : Nat := stopStageAux n (n + 1) 0

/-- Characterization of `stopStage n`: every `e < stopStage n` has `stageLen e ≤ n`, and
`n < stageLen (stopStage n)`. -/
theorem stopStage_spec (n : Nat) :
    stopStage n ≤ n ∧
    (∀ e < stopStage n, stageLen e ≤ n) ∧
    n < stageLen (stopStage n) := by
  have haux : ∀ (fuel e : Nat), e + fuel = n + 1 → (∀ e' < e, stageLen e' ≤ n) →
      stopStageAux n fuel e ≤ n ∧
      (∀ e' < stopStageAux n fuel e, stageLen e' ≤ n) ∧
      n < stageLen (stopStageAux n fuel e) := by
    intro fuel; induction fuel with
    | zero =>
        intro e he hprev
        have h1 := hprev n (by omega)
        have h2 := add_le_stageLen n
        omega
    | succ f ih =>
        intro e he hprev
        simp only [stopStageAux]
        by_cases hlt : n < stageLen e
        · simp only [hlt, ↓reduceIte]
          exact ⟨by omega, hprev, by simp⟩
        · simp only [hlt, ↓reduceIte]
          have he_lt_n : e < n := by
            by_contra hge
            have : e = n := by omega
            subst this
            have := add_le_stageLen e; omega
          exact ih (e + 1) (by omega) (fun e' he' => by
            by_cases h1 : e' = e
            · subst h1; omega
            · exact hprev e' (by omega))
  exact haux (n + 1) 0 (by omega) (fun _ h => by omega)

/-- Language defined by `genHist stepFn`: evaluates `x` against the prefix up to `stopStage |x|`. -/
def genLang (stepFn : Word → Word → Nat → List (Word × Bool) → Word × Bool) (x : Word) : Bool :=
  evalHist (genHist stepFn (stopStage x.length)) x

/-- Key lookup invariant for `genHist`: if every stage `e` produces a key of length `≥ stageLen e`
and keys at distinct stages are distinct, then `lookupStageHist (genHist stepFn m) y` matches
stage `e` whenever `e < m`, and returns `none` for keys outside `{key_0, ..., key_{m-1}}`. -/
theorem lookupStageHist_genHist
    (stepFn : Word → Word → Nat → List (Word × Bool) → Word × Bool)
    (hinj : ∀ e₁ e₂, e₁ ≠ e₂ →
      (stepFn (natToBits e₁) (stageWord e₁) (2 ^ stageLen e₁) (genHist stepFn e₁)).1 ≠
      (stepFn (natToBits e₂) (stageWord e₂) (2 ^ stageLen e₂) (genHist stepFn e₂)).1) :
    ∀ (m : Nat) (y : Word),
      (∀ e < m,
        y = (stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) (genHist stepFn e)).1 →
        lookupStageHist (genHist stepFn m) y =
          some (stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) (genHist stepFn e)).2) ∧
      ((∀ e < m,
        y ≠ (stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) (genHist stepFn e)).1) →
        lookupStageHist (genHist stepFn m) y = none) := by
  intro m; induction m with
  | zero =>
      intro y; exact ⟨fun e he => by omega, fun _ => by simp [genHist, lookupStageHist]⟩
  | succ k ih =>
      intro y
      let kEntry := stepFn (natToBits k) (stageWord k) (2 ^ stageLen k) (genHist stepFn k)
      constructor
      · intro e he hy
        simp only [genHist, lookupStageHist]
        by_cases hek : e = k
        · subst hek; simp [hy]
        · have hne : kEntry.1 ≠ y := by rw [hy]; exact hinj k e (Ne.symm hek)
          have hbf : (kEntry.1 == y) = false :=
            Bool.eq_false_iff.mpr fun h => hne (beq_iff_eq.mp h)
          have hbf' : ((stepFn (natToBits k) (stageWord k) (2 ^ stageLen k)
              (genHist stepFn k)).1 == y) = false := hbf
          simp only [hbf', Bool.false_eq_true, ↓reduceIte]
          exact (ih y).1 e (by omega) hy
      · intro hno
        simp only [genHist, lookupStageHist]
        have hne : kEntry.1 ≠ y := (hno k (by omega)).symm
        have hbf : ((stepFn (natToBits k) (stageWord k) (2 ^ stageLen k)
            (genHist stepFn k)).1 == y) = false :=
          Bool.eq_false_iff.mpr fun h => hne (beq_iff_eq.mp h)
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        exact (ih y).2 (fun e he => hno e (by omega))

/-- Agreement of `evalHist (genHist stepFn m) y` with `genLang stepFn y` whenever every stage
`e` has key length `≥ stageLen e`, keys are injective across stages, and `|y| < stageLen m`. -/
theorem evalHist_genHist_eq_genLang
    (stepFn : Word → Word → Nat → List (Word × Bool) → Word × Bool)
    (hlen : ∀ e, stageLen e ≤
      (stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) (genHist stepFn e)).1.length)
    (hinj : ∀ e₁ e₂, e₁ ≠ e₂ →
      (stepFn (natToBits e₁) (stageWord e₁) (2 ^ stageLen e₁) (genHist stepFn e₁)).1 ≠
      (stepFn (natToBits e₂) (stageWord e₂) (2 ^ stageLen e₂) (genHist stepFn e₂)).1)
    {m : Nat} {y : Word} (hy : y.length < stageLen m) :
    evalHist (genHist stepFn m) y = genLang stepFn y := by
  have hs := stopStage_spec y.length
  by_cases hex : ∃ e, y = (stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) (genHist stepFn e)).1
  · rcases hex with ⟨e, heq⟩
    have hle_y : stageLen e ≤ y.length := by rw [heq]; exact hlen e
    have he_m : e < m := stageLen_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hle_y hy)
    have he_s : e < stopStage y.length :=
      stageLen_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hle_y hs.2.2)
    simp only [genLang, evalHist,
      (lookupStageHist_genHist stepFn hinj m y).1 e he_m heq,
      (lookupStageHist_genHist stepFn hinj (stopStage y.length) y).1 e he_s heq]
  · have hno : ∀ e, y ≠
        (stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) (genHist stepFn e)).1 :=
      fun e h => hex ⟨e, h⟩
    simp only [genLang, evalHist,
      (lookupStageHist_genHist stepFn hinj m y).2 (fun e _ => hno e),
      (lookupStageHist_genHist stepFn hinj (stopStage y.length) y).2 (fun e _ => hno e)]

/-- Exact stage-key value of `genLang`: on stage `e`'s key, `genLang stepFn` equals stage `e`'s
recorded bit. -/
theorem genLang_key_eq
    (stepFn : Word → Word → Nat → List (Word × Bool) → Word × Bool)
    (hlen : ∀ e, stageLen e ≤
      (stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) (genHist stepFn e)).1.length)
    (hinj : ∀ e₁ e₂, e₁ ≠ e₂ →
      (stepFn (natToBits e₁) (stageWord e₁) (2 ^ stageLen e₁) (genHist stepFn e₁)).1 ≠
      (stepFn (natToBits e₂) (stageWord e₂) (2 ^ stageLen e₂) (genHist stepFn e₂)).1)
    (e : Nat) :
    let entry := stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) (genHist stepFn e)
    genLang stepFn entry.1 = entry.2 := by
  intro entry
  have hs := stopStage_spec entry.1.length
  have he_lt : e < stopStage entry.1.length :=
    stageLen_strictMono.lt_iff_lt.mp (lt_of_le_of_lt (hlen e) hs.2.2)
  have hlk := (lookupStageHist_genHist stepFn hinj (stopStage entry.1.length) entry.1).1 e he_lt rfl
  rw [genLang, evalHist, hlk]

/-- On any word `y` not equal to any stage key, `genLang stepFn y = baseDiagVal y`. -/
theorem genLang_nonKey
    (stepFn : Word → Word → Nat → List (Word × Bool) → Word × Bool)
    (hinj : ∀ e₁ e₂, e₁ ≠ e₂ →
      (stepFn (natToBits e₁) (stageWord e₁) (2 ^ stageLen e₁) (genHist stepFn e₁)).1 ≠
      (stepFn (natToBits e₂) (stageWord e₂) (2 ^ stageLen e₂) (genHist stepFn e₂)).1)
    {y : Word}
    (hno : ∀ e, y ≠
      (stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) (genHist stepFn e)).1) :
    genLang stepFn y = baseDiagVal y := by
  simp only [genLang, evalHist,
    (lookupStageHist_genHist stepFn hinj (stopStage y.length) y).2 (fun e _ => hno e)]

/-- Step body of the unified stage-history runner `runHistProg`.
Environment: `var 0 = [bit]`, `var 1 = pairWord (pairWord eBits s) (pairWord hEnc done)`,
`var 2 = x`. -/
def runHistStep (stepProg : OracleProg) : OracleProg :=
  .ite (.sndE (.sndE (.var 1))) (.var 1)
    (.ite (.eqWord (.loopBits (.sndE (.fstE (.var 1))) (.var 2) (.unary .tailW (.var 1)))
        (.const []))
      (.ite (.eqWord (.loopBits (.var 2) (.sndE (.fstE (.var 1))) (.unary .tailW (.var 1)))
          (.const []))
        (.letE (.letE (.sndE (.fstE (.var 1))) (clampVars 1 doubleProg))
          (.letE (.letE (.pairE (.fstE (.var 2)) (.pairE (.var 0) (.fstE (.sndE (.var 2)))))
              (clampVars 1 stepProg))
            (.pairE (.fstE (.var 3))
              (.pairE (.pairE (.var 0) (.fstE (.sndE (.var 3)))) (.const [true])))))
        (.pairE (.fstE (.var 1)) (.pairE (.fstE (.sndE (.var 1))) (.const [true]))))
      (.letE (.letE (.sndE (.fstE (.var 1))) (clampVars 1 doubleProg))
        (.letE (.letE (.pairE (.fstE (.var 2)) (.pairE (.var 0) (.fstE (.sndE (.var 2)))))
            (clampVars 1 stepProg))
          (.pairE
            (.pairE (.letE (.fstE (.fstE (.var 3))) (clampVars 1 incWordProg))
              (.letE (.unary (.consBit true) (.unary (.consBit true) (.sndE (.fstE (.var 3)))))
                (clampVars 1 doubleProg)))
            (.pairE (.pairE (.var 0) (.fstE (.sndE (.var 3)))) (.const []))))))

/-- Unified oracle-free runner computing `[genLang stepFn x]` from any stage-step program
`stepProg`. -/
def runHistProg (stepProg : OracleProg) : OracleProg :=
  .letE
    (.loopBits (.unary (.consBit true) (.var 0))
      (.const (pairWord (pairWord [] (stageWord 0)) (pairWord [] [])))
      (runHistStep stepProg))
    (.letE (.pairE (.var 1) (.fstE (.sndE (.var 0)))) (clampVars 1 evalHistProg))

/-- `runHistProg stepProg` is oracle-free whenever `stepProg` is oracle-free. -/
theorem runHistProg_oracleFree {stepProg : OracleProg} (hof : OracleFree stepProg) :
    OracleFree (runHistProg stepProg) := by
  simp only [runHistProg, runHistStep, OracleFree,
    clampVars_oracleFree _ _ doubleProg_oracleFree,
    clampVars_oracleFree _ _ incWordProg_oracleFree,
    clampVars_oracleFree _ _ evalHistProg_oracleFree,
    clampVars_oracleFree _ _ hof, and_self]

/-- Length bound on `encStageHist (genHist stepFn e)` when every stage `e' < e` has key length
`≤ K`. -/
theorem encStageHist_genHist_length_le
    (stepFn : Word → Word → Nat → List (Word × Bool) → Word × Bool)
    (e K : Nat)
    (hK : ∀ e' < e,
      (stepFn (natToBits e') (stageWord e') (2 ^ stageLen e') (genHist stepFn e')).1.length ≤ K) :
    (encStageHist (genHist stepFn e)).length ≤ e * (4 * K + 8) := by
  induction e with
  | zero => simp [genHist, encStageHist]
  | succ m ih =>
      have hm := ih (fun e' he' => hK e' (by omega))
      have hk := hK m (by omega)
      simp only [encStageHist] at hm
      simp only [genHist, encStageHist, List.map_cons, encodeWordList, pairWord_length,
        List.length_singleton]
      have : (m + 1) * (4 * K + 8) = m * (4 * K + 8) + (4 * K + 8) := by
        rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Master evaluation bound for `runHistProg stepProg`: if `stepProg` implements `stepFn` within
fuel `Fstep` and key-length bound `K` on all stages `e` with `stageLen e ≤ x.length`, then
`runHistProg stepProg` returns `[genLang stepFn x]` within fuel polynomial in
`(|x|, 2^|x|, K, Fstep)`. -/
theorem evalProg_runHist
    (stepProg : OracleProg)
    (stepFn : Word → Word → Nat → List (Word × Bool) → Word × Bool)
    (x : Word) (K Fstep : Nat)
    (hK : ∀ e, stageLen e ≤ x.length →
      (stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) (genHist stepFn e)).1.length ≤ K)
    (hstep : ∀ e, stageLen e ≤ x.length →
      let entry := stepFn (natToBits e) (stageWord e) (2 ^ stageLen e) (genHist stepFn e)
      ∃ s, s ≤ Fstep ∧
        evalProg Fstep stepProg emptyOracle
          [pairWord (pairWord (natToBits e) (stageWord e))
            (pairWord (List.replicate (2 ^ stageLen e) true)
              (encStageHist (genHist stepFn e)))] =
          some (pairWord entry.1 [entry.2], s)) :
    let n := x.length
    let H := (n + 1) * (4 * K + 8)
    let S := Fstep + 60 * 2 ^ n + 30 * (n + 2) * (n + 2) + 20 * H + 30 * K + 800
    let F := (n + 1) * S + (H + 1) * (12 * (H + n) + 70) + 12 * H + 12 * n + 300
    ∃ s, s ≤ F ∧
      evalProg F (runHistProg stepProg) emptyOracle [x] =
        some ([genLang stepFn x], s) := by
  intro n H S F
  have hdone : ∀ (xs a b : Word),
      ∃ s, s ≤ xs.length * 8 ∧
        evalLoop (xs.length * 8) xs (pairWord a (pairWord b [true])) (runHistStep stepProg)
          emptyOracle [x] = some (pairWord a (pairWord b [true]), s) := by
    intro xs a b; induction xs with
    | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
    | cons c cs ih =>
        let e1 := [c] :: pairWord a (pairWord b [true]) :: [x]
        have hsnd : evalProg 3 (.sndE (.sndE (.var 1))) emptyOracle e1 = some ([true], 3) := by
          have u := evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
          simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
        have hst := evalProg_ite_of (f := 7)
          (f' := .ite (.eqWord (.loopBits (.sndE (.fstE (.var 1))) (.var 2) (.unary .tailW (.var 1)))
              (.const []))
            (.ite (.eqWord (.loopBits (.var 2) (.sndE (.fstE (.var 1))) (.unary .tailW (.var 1)))
                (.const []))
              (.letE (.letE (.sndE (.fstE (.var 1))) (clampVars 1 doubleProg))
                (.letE (.letE (.pairE (.fstE (.var 2)) (.pairE (.var 0) (.fstE (.sndE (.var 2)))))
                    (clampVars 1 stepProg))
                  (.pairE (.fstE (.var 3))
                    (.pairE (.pairE (.var 0) (.fstE (.sndE (.var 3)))) (.const [true])))))
              (.pairE (.fstE (.var 1)) (.pairE (.fstE (.sndE (.var 1))) (.const [true]))))
            (.letE (.letE (.sndE (.fstE (.var 1))) (clampVars 1 doubleProg))
              (.letE (.letE (.pairE (.fstE (.var 2)) (.pairE (.var 0) (.fstE (.sndE (.var 2)))))
                  (clampVars 1 stepProg))
                (.pairE
                  (.pairE (.letE (.fstE (.fstE (.var 3))) (clampVars 1 incWordProg))
                    (.letE (.unary (.consBit true) (.unary (.consBit true) (.sndE (.fstE (.var 3)))))
                      (clampVars 1 doubleProg)))
                  (.pairE (.pairE (.var 0) (.fstE (.sndE (.var 3)))) (.const []))))))
          hsnd
          (by simpa [wordToBool, e1] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1)
          (by omega)
        rcases ih with ⟨s2, _, he2⟩
        have hres := evalLoop_cons_of (f := (cs.length + 1) * 8)
          (by simpa [runHistStep] using hst) he2 (by omega)
        exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, hres⟩
  have hstop := stopStage_spec n
  have hloop : ∀ (xs : Word) (e : Nat),
      e ≤ stopStage n →
      stopStage n - e + 1 ≤ xs.length →
      stageLen e ≤ 2 * 2 ^ n + 16 →
      ∃ sA s, s ≤ xs.length * S ∧
        evalLoop (xs.length * S) xs
          (pairWord (pairWord (natToBits e) (stageWord e))
            (pairWord (encStageHist (genHist stepFn e)) []))
          (runHistStep stepProg) emptyOracle [x] =
          some (pairWord sA (pairWord (encStageHist (genHist stepFn (stopStage n))) [true]), s) := by
    intro xs; induction xs with
    | nil => intro e _ hrem _; simp at hrem
    | cons c cs ih =>
        intro e he_le hrem hsl_bound
        let eb := natToBits e
        let sw := stageWord e
        let hE := encStageHist (genHist stepFn e)
        let acc := pairWord (pairWord eb sw) (pairWord hE [])
        let e1 := [c] :: acc :: [x]
        have heb_len : eb.length ≤ n + 1 := by
          have h1 := natToBits_length_le e
          have h2 : e ≤ n := le_trans he_le hstop.1
          dsimp only [eb]; omega
        have hhE_len : hE.length ≤ H := by
          have h1 := encStageHist_genHist_length_le stepFn e K (fun e' he' =>
            hK e' (hstop.2.1 e' (lt_of_lt_of_le he' he_le)))
          have h2 : e ≤ n := le_trans he_le hstop.1
          have h3 : e * (4 * K + 8) ≤ (n + 1) * (4 * K + 8) :=
            Nat.mul_le_mul_right _ (by omega)
          exact le_trans h1 h3
        have hsndD : evalProg 3 (.sndE (.sndE (.var 1))) emptyOracle e1 = some ([], 3) := by
          have u := evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
          simpa [e1, acc, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
        have hsw1 : evalProg 3 (.sndE (.fstE (.var 1))) emptyOracle e1 = some (sw, 3) := by
          have u := evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
          simpa [e1, acc, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
        have hx1 : evalProg 1 (.var 2) emptyOracle e1 = some (x, 1) := by
          simpa [e1] using evalProg_var_of (f := 1) (by omega) 2 emptyOracle e1
        rcases evalLoop_drop sw x e1 with ⟨sDX, _, hDX⟩
        have hremX := evalProg_loopBits_of (f := 4 * sw.length + 8) hsw1 hx1 hDX (by omega)
        have heqX := evalProg_binary_of (op := .eqWord) (f := 4 * sw.length + n + 16)
          hremX (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e1)
          (by simp [binOpCost, n]; omega)
        have hsw_len : sw.length = stageLen e := by simp [sw, stageWord]
        by_cases hlt_stop : e < stopStage n
        · -- `stageLen e ≤ n`
          have hle_n : stageLen e ≤ n := hstop.2.1 e hlt_stop
          have hpow_le : 2 ^ stageLen e ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hle_n
          have hbud_len : (List.replicate (2 ^ stageLen e) true).length = 2 ^ stageLen e := by simp
          -- Subcases: `stageLen e < n` vs `stageLen e = n`
          by_cases hsl_lt : stageLen e < n
          · -- `remX ≠ []` (`x.drop (stageLen e) ≠ []`)
            have hdx_ne : x.drop sw.length ≠ [] := by
              intro hnil; have := List.drop_eq_nil_iff.mp hnil; omega
            have hbfX : ((x.drop sw.length) == []) = false :=
              Bool.eq_false_iff.mpr fun h => hdx_ne (beq_iff_eq.mp h)
            -- Compute `bud = doubleProg sw`
            rcases evalProg_double sw [] with ⟨sDb, _, hDb⟩
            have hDb' : evalProg (4 * 2 ^ sw.length + 10 * sw.length + 10)
                (clampVars 1 doubleProg) emptyOracle (sw :: e1) =
                some (List.replicate (2 ^ sw.length) true, sDb) := by
              rw [evalProg_clamp1_cons]; exact hDb
            have hletB := evalProg_letE_of (f := 4 * 2 ^ n + 10 * n + 20) hsw1 hDb'
              (by rw [hsw_len]; omega)
            let bud := List.replicate (2 ^ stageLen e) true
            let e2 := bud :: e1
            have hfst2 : evalProg 2 (.fstE (.var 2)) emptyOracle e2 =
                some (pairWord eb sw, 2) := by
              simpa [e2, e1, acc, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e2) (by omega)
            have hbud2 : evalProg 1 (.var 0) emptyOracle e2 = some (bud, 1) := by
              simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
            have hh2 : evalProg 3 (.fstE (.sndE (.var 2))) emptyOracle e2 = some (hE, 3) := by
              have u := evalProg_unary_of (op := .sndW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e2) (by omega)
              simpa [e2, e1, acc, evalUnaryOp] using
                evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
            have hprBH := evalProg_binary_of (op := .pairW) (f := 2 * 2 ^ n + H + 12) hbud2 hh2
              (by simp [binOpCost, bud]; omega)
            have harg := evalProg_binary_of (op := .pairW)
              (f := 4 * 2 ^ n + 2 * H + 8 * n + 40) hfst2 hprBH
              (by simp [binOpCost, evalBinOp, pairWord_length, bud]; omega)
            let entry := stepFn eb sw (2 ^ stageLen e) (genHist stepFn e)
            have hk_le : entry.1.length ≤ K := hK e hle_n
            rcases hstep e hle_n with ⟨sSt, _, hSt⟩
            have hSt' : evalProg Fstep (clampVars 1 stepProg) emptyOracle
                (pairWord (pairWord eb sw) (pairWord bud hE) :: e2) =
                some (pairWord entry.1 [entry.2], sSt) := by
              rw [evalProg_clamp1_cons]; exact hSt
            have hletSt := evalProg_letE_of (f := Fstep + 4 * 2 ^ n + 2 * H + 8 * n + 50)
              (by simpa [evalBinOp] using harg) hSt' (by omega)
            let e3 := pairWord entry.1 [entry.2] :: e2
            -- `incWord eb`
            have heb3 : evalProg 3 (.fstE (.fstE (.var 3))) emptyOracle e3 = some (eb, 3) := by
              have u := evalProg_unary_of (op := .fstW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e3) (by omega)
              simpa [e3, e2, e1, acc, evalUnaryOp] using
                evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
            rcases evalProg_incWord eb [] with ⟨sInc, _, hInc⟩
            have hInc' : evalProg ((eb.length + 1) * (4 * eb.length + 40))
                (clampVars 1 incWordProg) emptyOracle (eb :: e3) = some (incWord eb, sInc) := by
              rw [evalProg_clamp1_cons]; exact hInc
            have hletInc := evalProg_letE_of (f := (n + 2) * (4 * n + 48) + 10) heb3 hInc'
              (by have := Nat.mul_le_mul (show eb.length + 1 ≤ n + 2 by omega)
                    (show 4 * eb.length + 40 ≤ 4 * n + 48 by omega); omega)
            -- `doubleProg (true :: true :: sw)`
            have hsw3 : evalProg 3 (.sndE (.fstE (.var 3))) emptyOracle e3 = some (sw, 3) := by
              have u := evalProg_unary_of (op := .fstW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e3) (by omega)
              simpa [e3, e2, e1, acc, evalUnaryOp] using
                evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
            have hsw3_tt : evalProg 5 (.unary (.consBit true) (.unary (.consBit true)
                (.sndE (.fstE (.var 3))))) emptyOracle e3 = some (true :: true :: sw, 5) := by
              have u1 := evalProg_unary_of (op := .consBit true) (f := 4) hsw3 (by omega)
              simpa [evalUnaryOp] using evalProg_unary_of (op := .consBit true) (f := 5) u1 (by omega)
            rcases evalProg_double (true :: true :: sw) [] with ⟨sD2, _, hD2⟩
            have hD2' : evalProg (4 * 2 ^ (stageLen e + 2) + 10 * (stageLen e + 2) + 10)
                (clampVars 1 doubleProg) emptyOracle ((true :: true :: sw) :: e3) =
                some (List.replicate (2 ^ (stageLen e + 2)) true, sD2) := by
              rw [evalProg_clamp1_cons]
              simpa [sw, stageWord] using hD2
            have hpow2_le : 2 ^ (stageLen e + 2) ≤ 2 * 2 ^ n := by
              have h1 : stageLen e + 2 ≤ n + 1 := by omega
              calc 2 ^ (stageLen e + 2) ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) h1
                _ = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
            have hletD2 := evalProg_letE_of (f := 8 * 2 ^ n + 10 * n + 40) hsw3_tt hD2' (by omega)
            have hprES := evalProg_binary_of (op := .pairW)
              (f := (n + 2) * (4 * n + 48) + 10 * 2 ^ n + 16 * n + 80) hletInc hletD2
              (by simp [binOpCost]; have := incWord_length_le eb; omega)
            -- `pairWord (pairWord entry hE) []`
            have hent3 : evalProg 1 (.var 0) emptyOracle e3 = some (pairWord entry.1 [entry.2], 1) := by
              simpa [e3] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e3
            have hh3 : evalProg 3 (.fstE (.sndE (.var 3))) emptyOracle e3 = some (hE, 3) := by
              have u := evalProg_unary_of (op := .sndW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e3) (by omega)
              simpa [e3, e2, e1, acc, evalUnaryOp] using
                evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
            have hprEH := evalProg_binary_of (op := .pairW) (f := 4 * K + H + 20) hent3 hh3
              (by simp [binOpCost, pairWord_length]; omega)
            have hprEHD := evalProg_binary_of (op := .pairW) (f := 12 * K + 3 * H + 44) hprEH
              (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e3)
              (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
            have hprAll := evalProg_binary_of (op := .pairW)
              (f := (n + 2) * (4 * n + 48) + 16 * 2 ^ n + 24 * n + 24 * K + 5 * H + 200)
              hprES hprEHD
              (by simp [binOpCost, evalBinOp, pairWord_length]
                  have := incWord_length_le eb; omega)
            have hbody2 := evalProg_letE_of
              (f := Fstep + (n + 2) * (4 * n + 48) + 20 * 2 ^ n + 32 * n + 24 * K + 7 * H + 260)
              hletSt hprAll (by omega)
            have hbody1 := evalProg_letE_of
              (f := Fstep + (n + 2) * (4 * n + 48) + 24 * 2 ^ n + 42 * n + 24 * K + 7 * H + 285)
              (by simpa [hsw_len, bud] using hletB) hbody2 (by omega)
            have hiX := evalProg_ite_of
              (f := Fstep + (n + 2) * (4 * n + 48) + 24 * 2 ^ n + 48 * n + 24 * K + 7 * H + 310)
              (t := .ite (.eqWord (.loopBits (.var 2) (.sndE (.fstE (.var 1))) (.unary .tailW (.var 1)))
                  (.const []))
                (.letE (.letE (.sndE (.fstE (.var 1))) (clampVars 1 doubleProg))
                  (.letE (.letE (.pairE (.fstE (.var 2)) (.pairE (.var 0) (.fstE (.sndE (.var 2)))))
                      (clampVars 1 stepProg))
                    (.pairE (.fstE (.var 3))
                      (.pairE (.pairE (.var 0) (.fstE (.sndE (.var 3)))) (.const [true])))))
                (.pairE (.fstE (.var 1)) (.pairE (.fstE (.sndE (.var 1))) (.const [true]))))
              heqX (by simpa [evalBinOp, wordToBool, hbfX] using hbody1)
              (by rw [hsw_len]; omega)
            have hst := evalProg_ite_of
              (f := Fstep + (n + 2) * (4 * n + 48) + 24 * 2 ^ n + 48 * n + 24 * K + 7 * H + 320)
              (t := .var 1) hsndD (by simpa [wordToBool] using hiX) (by omega)
            have hnext_acc :
                pairWord (pairWord (incWord eb) (List.replicate (2 ^ (stageLen e + 2)) true))
                  (pairWord (pairWord (pairWord entry.1 [entry.2]) hE) []) =
                pairWord (pairWord (natToBits (e + 1)) (stageWord (e + 1)))
                  (pairWord (encStageHist (genHist stepFn (e + 1))) []) := by
              dsimp only [entry, eb, sw, hE]
              simp only [incWord_natToBits, stageWord, stageLen, encStageHist, genHist,
                List.map_cons, encodeWordList]
            rcases ih (e + 1) (by omega) (by simp at hrem; omega)
              (by simpa [stageLen] using le_trans hpow2_le (Nat.le_add_right _ 16)) with ⟨sA, s2, _, he2⟩
            have hS_ok : (Fstep + (n + 2) * (4 * n + 48) + 24 * 2 ^ n + 48 * n +
                24 * K + 7 * H + 320) + 1 ≤ S := by
              dsimp only [S]; nlinarith
            have hres := evalLoop_cons_of (f := (cs.length + 1) * S)
              (by simpa [runHistStep, evalBinOp, hnext_acc] using hst) he2 (add_step_le hS_ok)
            exact ⟨sA, _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, hres⟩
          · -- `stageLen e = n`, so `e + 1 = stopStage n`!
            have hsl_eq : stageLen e = n := by omega
            have hstop_eq : e + 1 = stopStage n := by
              by_contra hne
              have hlt2 : e + 1 < stopStage n := by omega
              have hle2 := hstop.2.1 (e + 1) hlt2
              have := stageLen_strictMono (show e < e + 1 by omega)
              omega
            have hdx_nil : x.drop sw.length = [] := List.drop_eq_nil_iff.mpr (by omega)
            have hds_nil : sw.drop x.length = [] := List.drop_eq_nil_iff.mpr (by omega)
            rcases evalLoop_drop x sw e1 with ⟨sDS, _, hDS⟩
            have hremS := evalProg_loopBits_of (f := 4 * n + 8) hx1 hsw1 hDS (by omega)
            have heqS := evalProg_binary_of (op := .eqWord) (f := 5 * n + 16)
              hremS (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e1)
              (by simp [binOpCost]; omega)
            -- Compute `bud = doubleProg sw`
            rcases evalProg_double sw [] with ⟨sDb, _, hDb⟩
            have hDb' : evalProg (4 * 2 ^ sw.length + 10 * sw.length + 10)
                (clampVars 1 doubleProg) emptyOracle (sw :: e1) =
                some (List.replicate (2 ^ sw.length) true, sDb) := by
              rw [evalProg_clamp1_cons]; exact hDb
            have hletB := evalProg_letE_of (f := 4 * 2 ^ n + 10 * n + 20) hsw1 hDb'
              (by rw [hsw_len]; omega)
            let bud := List.replicate (2 ^ stageLen e) true
            let e2 := bud :: e1
            have hfst2 : evalProg 2 (.fstE (.var 2)) emptyOracle e2 =
                some (pairWord eb sw, 2) := by
              simpa [e2, e1, acc, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e2) (by omega)
            have hbud2 : evalProg 1 (.var 0) emptyOracle e2 = some (bud, 1) := by
              simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
            have hh2 : evalProg 3 (.fstE (.sndE (.var 2))) emptyOracle e2 = some (hE, 3) := by
              have u := evalProg_unary_of (op := .sndW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e2) (by omega)
              simpa [e2, e1, acc, evalUnaryOp] using
                evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
            have hprBH := evalProg_binary_of (op := .pairW) (f := 2 * 2 ^ n + H + 12) hbud2 hh2
              (by simp [binOpCost, bud]; omega)
            have harg := evalProg_binary_of (op := .pairW)
              (f := 4 * 2 ^ n + 2 * H + 8 * n + 40) hfst2 hprBH
              (by simp [binOpCost, evalBinOp, pairWord_length, bud]; omega)
            let entry := stepFn eb sw (2 ^ stageLen e) (genHist stepFn e)
            have hk_le : entry.1.length ≤ K := hK e hle_n
            rcases hstep e hle_n with ⟨sSt, _, hSt⟩
            have hSt' : evalProg Fstep (clampVars 1 stepProg) emptyOracle
                (pairWord (pairWord eb sw) (pairWord bud hE) :: e2) =
                some (pairWord entry.1 [entry.2], sSt) := by
              rw [evalProg_clamp1_cons]; exact hSt
            have hletSt := evalProg_letE_of (f := Fstep + 4 * 2 ^ n + 2 * H + 8 * n + 50)
              (by simpa [evalBinOp] using harg) hSt' (by omega)
            let e3 := pairWord entry.1 [entry.2] :: e2
            have hfst3 : evalProg 2 (.fstE (.var 3)) emptyOracle e3 = some (pairWord eb sw, 2) := by
              simpa [e3, e2, e1, acc, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e3) (by omega)
            have hent3 : evalProg 1 (.var 0) emptyOracle e3 = some (pairWord entry.1 [entry.2], 1) := by
              simpa [e3] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e3
            have hh3 : evalProg 3 (.fstE (.sndE (.var 3))) emptyOracle e3 = some (hE, 3) := by
              have u := evalProg_unary_of (op := .sndW) (f := 2)
                (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e3) (by omega)
              simpa [e3, e2, e1, acc, evalUnaryOp] using
                evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
            have hprEH := evalProg_binary_of (op := .pairW) (f := 4 * K + H + 20) hent3 hh3
              (by simp [binOpCost, pairWord_length]; omega)
            have hprEHD := evalProg_binary_of (op := .pairW) (f := 12 * K + 3 * H + 48) hprEH
              (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e3)
              (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
            have hprAll := evalProg_binary_of (op := .pairW)
              (f := 24 * K + 5 * H + 12 * n + 110) hfst3 hprEHD
              (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
            have hbody2 := evalProg_letE_of
              (f := Fstep + 4 * 2 ^ n + 20 * n + 24 * K + 7 * H + 170) hletSt hprAll (by omega)
            have hbody1 := evalProg_letE_of
              (f := Fstep + 8 * 2 ^ n + 30 * n + 24 * K + 7 * H + 200)
              (by simpa [hsw_len, bud] using hletB) hbody2 (by omega)
            have hiS := evalProg_ite_of
              (f := Fstep + 8 * 2 ^ n + 36 * n + 24 * K + 7 * H + 225)
              (f' := .pairE (.fstE (.var 1)) (.pairE (.fstE (.sndE (.var 1))) (.const [true])))
              heqS (by simpa [evalBinOp, wordToBool, hds_nil] using hbody1) (by omega)
            have hiX := evalProg_ite_of
              (f := Fstep + 8 * 2 ^ n + 42 * n + 24 * K + 7 * H + 250)
              (f' := .letE (.letE (.sndE (.fstE (.var 1))) (clampVars 1 doubleProg))
                (.letE (.letE (.pairE (.fstE (.var 2)) (.pairE (.var 0) (.fstE (.sndE (.var 2)))))
                    (clampVars 1 stepProg))
                  (.pairE
                    (.pairE (.letE (.fstE (.fstE (.var 3))) (clampVars 1 incWordProg))
                      (.letE (.unary (.consBit true) (.unary (.consBit true) (.sndE (.fstE (.var 3)))))
                        (clampVars 1 doubleProg)))
                    (.pairE (.pairE (.var 0) (.fstE (.sndE (.var 3)))) (.const [])))))
              heqX (by simpa [evalBinOp, wordToBool, hdx_nil] using hiS) (by omega)
            have hst := evalProg_ite_of
              (f := Fstep + 8 * 2 ^ n + 42 * n + 24 * K + 7 * H + 260)
              (t := .var 1) hsndD (by simpa [wordToBool] using hiX) (by omega)
            have hnext_h : pairWord (pairWord entry.1 [entry.2]) hE =
                encStageHist (genHist stepFn (stopStage n)) := by
              rw [← hstop_eq]; dsimp only [entry, eb, sw, hE]
              simp only [encStageHist, genHist, List.map_cons, encodeWordList]
            rcases hdone cs (pairWord eb sw) (encStageHist (genHist stepFn (stopStage n)))
              with ⟨s2, _, he2⟩
            have he2' := evalLoop_mono (f₂ := cs.length * S)
              (Nat.mul_le_mul_left _ (by dsimp only [S]; omega)) he2
            have hS_ok : (Fstep + 8 * 2 ^ n + 42 * n + 24 * K + 7 * H + 260) + 1 ≤ S := by
              dsimp only [S]; nlinarith
            have hres := evalLoop_cons_of (f := (cs.length + 1) * S)
              (by simpa [runHistStep, evalBinOp, hnext_h] using hst) he2' (add_step_le hS_ok)
            exact ⟨pairWord eb sw, _,
              by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, hres⟩
        · -- `e = stopStage n`, so `n < stageLen e`, `remX = []`, `remS ≠ []`!
          have he_eq : e = stopStage n := by omega
          subst he_eq
          have hgt_n : n < stageLen (stopStage n) := hstop.2.2
          have hdx_nil : x.drop sw.length = [] := List.drop_eq_nil_iff.mpr (by omega)
          have hds_ne : sw.drop x.length ≠ [] := by
            intro hnil; have := List.drop_eq_nil_iff.mp hnil; omega
          have hbfS : ((sw.drop x.length) == []) = false :=
            Bool.eq_false_iff.mpr fun h => hds_ne (beq_iff_eq.mp h)
          rcases evalLoop_drop x sw e1 with ⟨sDS, _, hDS⟩
          have hremS := evalProg_loopBits_of (f := 4 * n + 8) hx1 hsw1 hDS (by omega)
          have heqS := evalProg_binary_of (op := .eqWord) (f := 4 * n + sw.length + 16)
            hremS (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e1)
            (by simp [binOpCost, n]; omega)
          have hfst1 : evalProg 2 (.fstE (.var 1)) emptyOracle e1 = some (pairWord eb sw, 2) := by
            simpa [e1, acc, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
          have hh1 : evalProg 3 (.fstE (.sndE (.var 1))) emptyOracle e1 = some (hE, 3) := by
            have u := evalProg_unary_of (op := .sndW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
            simpa [e1, acc, evalUnaryOp] using
              evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
          have hprHD := evalProg_binary_of (op := .pairW) (f := 2 * H + 12) hh1
            (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle e1)
            (by simp [binOpCost]; omega)
          have hprAll := evalProg_binary_of (op := .pairW)
            (f := 10 * n + 6 * sw.length + 5 * H + 60) hfst1 hprHD
            (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
          have hiS := evalProg_ite_of (f := 14 * n + 7 * sw.length + 5 * H + 84)
            (t := .letE (.letE (.sndE (.fstE (.var 1))) (clampVars 1 doubleProg))
              (.letE (.letE (.pairE (.fstE (.var 2)) (.pairE (.var 0) (.fstE (.sndE (.var 2)))))
                  (clampVars 1 stepProg))
                (.pairE (.fstE (.var 3))
                  (.pairE (.pairE (.var 0) (.fstE (.sndE (.var 3)))) (.const [true])))))
            heqS (by simpa [evalBinOp, wordToBool, hbfS] using hprAll) (by omega)
          have hiX := evalProg_ite_of (f := 15 * n + 11 * sw.length + 5 * H + 108)
            (f' := .letE (.letE (.sndE (.fstE (.var 1))) (clampVars 1 doubleProg))
              (.letE (.letE (.pairE (.fstE (.var 2)) (.pairE (.var 0) (.fstE (.sndE (.var 2)))))
                  (clampVars 1 stepProg))
                (.pairE
                  (.pairE (.letE (.fstE (.fstE (.var 3))) (clampVars 1 incWordProg))
                    (.letE (.unary (.consBit true) (.unary (.consBit true) (.sndE (.fstE (.var 3)))))
                      (clampVars 1 doubleProg)))
                  (.pairE (.pairE (.var 0) (.fstE (.sndE (.var 3)))) (.const [])))))
            heqX (by simpa [evalBinOp, wordToBool, hdx_nil] using hiS) (by omega)
          have hst := evalProg_ite_of (f := 15 * n + 11 * sw.length + 5 * H + 116)
            (t := .var 1) hsndD (by simpa [wordToBool] using hiX) (by omega)
          rcases hdone cs (pairWord eb sw) hE with ⟨s2, _, he2⟩
          have he2' := evalLoop_mono (f₂ := cs.length * S)
            (Nat.mul_le_mul_left _ (by dsimp only [S]; omega)) he2
          have hS_ok : (15 * n + 11 * sw.length + 5 * H + 116) + 1 ≤ S := by
            dsimp only [S]; rw [hsw_len]; nlinarith
          have hres := evalLoop_cons_of (f := (cs.length + 1) * S)
            (by simpa [runHistStep, evalBinOp] using hst) he2' (add_step_le hS_ok)
          exact ⟨pairWord eb sw, _,
            by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, hres⟩
  have hxs0 : evalProg 2 (.unary (.consBit true) (.var 0)) emptyOracle [x] = some (true :: x, 2) := by
    simpa [evalUnaryOp] using evalProg_unary_of (op := .consBit true) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [x]) (by omega)
  have hinit0 := evalProg_const_of
    (w := pairWord (pairWord [] (stageWord 0)) (pairWord [] []))
    (f := 100) (by simp [pairWord_length, stageWord, stageLen]) emptyOracle [x]
  have hpow0 : stageLen 0 ≤ 2 * 2 ^ n + 16 := by
    have := Nat.one_le_pow n 2 (by decide); rw [stageLen]; omega
  rcases hloop (true :: x) 0 (Nat.zero_le _) (by have := hstop.1; simp [n]; omega) hpow0
    with ⟨sA, sL, _, hL⟩
  have hL' : evalLoop ((n + 1) * S) (true :: x)
      (pairWord (pairWord [] (stageWord 0)) (pairWord [] []))
      (runHistStep stepProg) emptyOracle [x] =
      some (pairWord sA (pairWord (encStageHist (genHist stepFn (stopStage n))) [true]), sL) := by
    simpa [natToBits, genHist, encStageHist, encodeWordList, n] using hL
  have hlb := evalProg_loopBits_of (f := (n + 1) * S + 110) hxs0 hinit0 hL' (by omega)
  let hFin := genHist stepFn (stopStage n)
  let hFinE := encStageHist hFin
  let eOut := pairWord sA (pairWord hFinE [true]) :: [x]
  have hFin_le : hFinE.length ≤ H := by
    have h1 := encStageHist_genHist_length_le stepFn (stopStage n) K
      (fun e' he' => hK e' (hstop.2.1 e' he'))
    have h2 : stopStage n * (4 * K + 8) ≤ (n + 1) * (4 * K + 8) :=
      Nat.mul_le_mul_right _ (by omega)
    exact le_trans h1 h2
  have hxOut : evalProg 1 (.var 1) emptyOracle eOut = some (x, 1) := by
    simpa [eOut] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle eOut
  have hhOut : evalProg 3 (.fstE (.sndE (.var 0))) emptyOracle eOut = some (hFinE, 3) := by
    have u := evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle eOut) (by omega)
    simpa [eOut, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
  have hprOut := evalProg_binary_of (op := .pairW) (f := 2 * n + H + 12) hxOut hhOut
    (by simp [binOpCost, n]; omega)
  rcases evalProg_evalHist hFin x [] with ⟨sEH, _, hEH⟩
  have hEH' : evalProg ((H + 1) * (12 * (H + n) + 70) + 4 * n + 60) (clampVars 1 evalHistProg)
      emptyOracle (pairWord x hFinE :: eOut) = some ([evalHist hFin x], sEH) := by
    rw [evalProg_clamp1_cons]
    exact evalProg_mono (f₁ := (hFinE.length + 1) * (12 * (hFinE.length + x.length) + 70) +
        4 * x.length + 60)
      (by have hm := Nat.mul_le_mul (show hFinE.length + 1 ≤ H + 1 by omega)
            (show 12 * (hFinE.length + n) + 70 ≤ 12 * (H + n) + 70 by omega)
          dsimp only [n] at hm ⊢; omega)
      hEH
  have hletOut := evalProg_letE_of
    (f := (H + 1) * (12 * (H + n) + 70) + 6 * n + H + 80)
    (by simpa [evalBinOp] using hprOut) hEH' (by omega)
  have hres := evalProg_letE_of (f := F) hlb hletOut (by dsimp only [F]; omega)
  exact ⟨_, (evalProg_steps_le_fuel hres).2,
    by simpa [runHistProg, genLang, hFin, n] using hres⟩

/-! ## Section 2: Flagship Theorem 3A — Strict `≤_m^{SN} ⊊ ≤_{1-tt}^p` (`EEXP`) and `InE` Separations -/

private theorem pow2_mul_add_le_exp (a b c : Nat) :
    ∃ eb : ExpBound, ∀ n : Nat,
      a * (n + 2) ^ 5 * 2 ^ n + b * (n + 2) ^ 5 + c ≤ eb.eval n := by
  have hpb := polyBound_eventually_le_pow2 ⟨a + b + c + 10, 5⟩
  rcases hpb with ⟨k, hk⟩
  refine ⟨⟨k + 6⟩, fun n => ?_⟩
  simp only [ExpBound.eval]
  have hpoly : a * (n + 2) ^ 5 + b * (n + 2) ^ 5 + c ≤
      (a + b + c + 10) * (n + 2) ^ 5 := by
    have h1 : 1 ≤ (n + 2) ^ 5 := Nat.one_le_pow 5 (n + 2) (by omega)
    nlinarith
  have h2 : (a + b + c + 10) * (n + 2) ^ 5 ≤ 2 ^ (n + 1 + k) := by
    have := hk (n + 1 + k) (by omega)
    simp only [PolyBound.eval] at this
    have hmono : (n + 2) ^ 5 ≤ (n + 1 + k + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
    nlinarith
  have h3 : a * (n + 2) ^ 5 * 2 ^ n + b * (n + 2) ^ 5 + c ≤
      (a * (n + 2) ^ 5 + b * (n + 2) ^ 5 + c) * 2 ^ n := by
    have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    have h4 : b * (n + 2) ^ 5 + c ≤ (b * (n + 2) ^ 5 + c) * 2 ^ n :=
      Nat.le_mul_of_pos_right _ (by omega)
    have h5 : (a * (n + 2) ^ 5 + b * (n + 2) ^ 5 + c) * 2 ^ n =
        a * (n + 2) ^ 5 * 2 ^ n + (b * (n + 2) ^ 5 + c) * 2 ^ n := by ring
    omega
  calc a * (n + 2) ^ 5 * 2 ^ n + b * (n + 2) ^ 5 + c
      ≤ (a + b + c + 10) * (n + 2) ^ 5 * 2 ^ n := le_trans h3 (Nat.mul_le_mul_right _ hpoly)
    _ ≤ 2 ^ (n + 1 + k) * 2 ^ n := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (2 * n + 1 + k) := by rw [← Nat.pow_add]; congr 1; omega
    _ ≤ 2 ^ ((k + 6) * (n + 1)) := by
        apply Nat.pow_le_pow_right (by decide); nlinarith

/-- Doubly-exponential dominance: `a * 2^(2^n + 1) * (2^n + 4)^4 + b * (n + 2)^5` is
dominated by some `EExpBound`. -/
theorem eexp_dom_of_pow2_pow2 (a b : Nat) :
    ∃ eb : EExpBound, ∀ n : Nat,
      a * 2 ^ (2 ^ n + 1) * (2 ^ n + 4) ^ 4 + b * (n + 2) ^ 5 ≤ eb.eval n := by
  rcases pow2_mul_add_le_exp a b (a + b + 100) with ⟨ebE, hebE⟩
  refine ⟨⟨ebE.c + 7⟩, fun n => ?_⟩
  simp only [EExpBound.eval]
  have h1 : a * (2 ^ n + 4) ^ 4 ≤ 2 ^ (ebE.c * (n + 1) + 4 * n + 20) := by
    have hpoly : a * (2 ^ n + 4) ^ 4 ≤ a * (8 * 2 ^ n) ^ 4 := by
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      have := Nat.one_le_pow n 2 (by decide); omega
    have h84 : (8 * 2 ^ n) ^ 4 = 2 ^ (4 * n + 12) := by
      have : 8 * 2 ^ n = 2 ^ (n + 3) := by rw [Nat.pow_add]; ring
      rw [this, ← Nat.pow_mul]; congr 1; omega
    have ha_le : a ≤ 2 ^ (ebE.c * (n + 1)) := by
      have := hebE n; simp only [ExpBound.eval] at this
      have hp : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
      have hp5 : 1 ≤ (n + 2) ^ 5 := Nat.one_le_pow 5 (n + 2) (by omega)
      have h1 : a ≤ a * (n + 2) ^ 5 := Nat.le_mul_of_pos_right a (by omega)
      have h2 : a * (n + 2) ^ 5 ≤ a * (n + 2) ^ 5 * 2 ^ n := Nat.le_mul_of_pos_right _ (by omega)
      omega
    calc a * (2 ^ n + 4) ^ 4
        ≤ a * 2 ^ (4 * n + 12) := by rw [← h84]; exact hpoly
      _ ≤ 2 ^ (ebE.c * (n + 1)) * 2 ^ (4 * n + 12) := Nat.mul_le_mul_right _ ha_le
      _ = 2 ^ (ebE.c * (n + 1) + 4 * n + 12) := by rw [← Nat.pow_add, Nat.add_assoc]
      _ ≤ 2 ^ (ebE.c * (n + 1) + 4 * n + 20) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb_le : b * (n + 2) ^ 5 ≤ 2 ^ (ebE.c * (n + 1)) := by
    have := hebE n; simp only [ExpBound.eval] at this; omega
  have hsum : a * 2 ^ (2 ^ n + 1) * (2 ^ n + 4) ^ 4 + b * (n + 2) ^ 5 ≤
      2 ^ (2 ^ n + ebE.c * (n + 1) + 4 * n + 24) := by
    have hmul : a * 2 ^ (2 ^ n + 1) * (2 ^ n + 4) ^ 4 =
        2 ^ (2 ^ n + 1) * (a * (2 ^ n + 4) ^ 4) := by ring
    rw [hmul]
    have h2 : 2 ^ (2 ^ n + 1) * (a * (2 ^ n + 4) ^ 4) ≤
        2 ^ (2 ^ n + 1) * 2 ^ (ebE.c * (n + 1) + 4 * n + 20) := Nat.mul_le_mul_left _ h1
    rw [← Nat.pow_add] at h2
    have h3 : 2 ^ (ebE.c * (n + 1)) ≤ 2 ^ (2 ^ n + 1 + (ebE.c * (n + 1) + 4 * n + 20)) := by
      apply Nat.pow_le_pow_right (by decide)
      have := Nat.one_le_pow n 2 (by decide); omega
    have h4 : 2 ^ (2 ^ n + 1 + (ebE.c * (n + 1) + 4 * n + 20)) +
        2 ^ (2 ^ n + 1 + (ebE.c * (n + 1) + 4 * n + 20)) =
        2 ^ (2 ^ n + ebE.c * (n + 1) + 4 * n + 22) := by
      have : 2 ^ n + ebE.c * (n + 1) + 4 * n + 22 =
          (2 ^ n + 1 + (ebE.c * (n + 1) + 4 * n + 20)) + 1 := by omega
      rw [this, Nat.pow_succ]; ring
    have h5 : 2 ^ (2 ^ n + ebE.c * (n + 1) + 4 * n + 22) ≤
        2 ^ (2 ^ n + ebE.c * (n + 1) + 4 * n + 24) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine le_trans hsum (Nat.pow_le_pow_right (by decide) ?_)
  have hexp_eq : (ebE.c + 7) * (n + 1) = ebE.c * (n + 1) + 7 * n + 7 := by ring
  have h2n : 2 ^ n ≤ 2 ^ ((ebE.c + 7) * (n + 1) - 1) := by
    apply Nat.pow_le_pow_right (by decide); rw [hexp_eq]; omega
  have hshift : ∀ t, t + 24 ≤ 2 ^ (t + 5) := by
    intro t; induction t with
    | zero => decide
    | succ k ih =>
        have : k + 1 + 5 = (k + 5) + 1 := by omega
        rw [this, Nat.pow_succ]; omega
  have hrest : ebE.c * (n + 1) + 4 * n + 24 ≤ 2 ^ ((ebE.c + 7) * (n + 1) - 1) := by
    have h1 := hshift (ebE.c * (n + 1) + 4 * n)
    have h2 : ebE.c * (n + 1) + 4 * n + 5 ≤ (ebE.c + 7) * (n + 1) - 1 := by rw [hexp_eq]; omega
    exact le_trans h1 (Nat.pow_le_pow_right (by decide) h2)
  have hdbl : 2 ^ ((ebE.c + 7) * (n + 1) - 1) + 2 ^ ((ebE.c + 7) * (n + 1) - 1) =
      2 ^ ((ebE.c + 7) * (n + 1)) := by
    have hpos : 1 ≤ (ebE.c + 7) * (n + 1) := by nlinarith
    conv_rhs => rw [show (ebE.c + 7) * (n + 1) = ((ebE.c + 7) * (n + 1) - 1) + 1 by omega,
      Nat.pow_succ]
    ring
  omega

/-- Every witness returned by `firstValidWit cV x B` has length at most `B + 1`. -/
theorem firstValidWit_length_le (cV x : Word) (B : Nat) {w : Word}
    (h : firstValidWit cV x B = some w) : w.length ≤ B + 1 := by
  have haux : ∀ (k m : Nat), m ≥ 1 → m + k ≤ 2 ^ (B + 1) + 1 →
      firstValidWitAux cV x B k (natToBits m) = some w → w.length ≤ B + 1 := by
    intro k; induction k with
    | zero => intro _ _ _ h0; simp [firstValidWitAux] at h0
    | succ k' ih =>
        intro m hm hle h0
        simp only [firstValidWitAux] at h0
        cases he : evalProg B (decodeProg (bitsToNat cV)) emptyOracle
            [pairWord x (dropLastWord (natToBits m))] with
        | none =>
            simp only [he, Bool.false_eq_true, ↓reduceIte, incWord_natToBits] at h0
            exact ih (m + 1) (by omega) (by omega) h0
        | some pr =>
            rcases pr with ⟨v, _⟩
            cases hvb : wordToBool v with
            | true =>
                simp only [he, hvb, ↓reduceIte, Option.some.injEq] at h0; subst h0
                have hlt : m < 2 ^ (B + 2) := by
                  have : 2 ^ (B + 2) = 2 * 2 ^ (B + 1) := by rw [Nat.pow_succ]; ring
                  have := Nat.one_le_pow (B + 1) 2 (by decide); omega
                have hlen : (natToBits m).length ≤ B + 2 := by
                  have hlt2 : ∀ (d t : Nat), t < 2 ^ d → (natToBits t).length ≤ d := by
                    intro d; induction d with
                    | zero => intro t ht; have : t = 0 := by simp at ht; omega
                              subst this; simp [natToBits]
                    | succ d' ihd =>
                        intro t ht
                        cases t with
                        | zero => simp [natToBits]
                        | succ t' =>
                            have hdiv : (t' + 1) / 2 < 2 ^ d' := by
                              rw [Nat.pow_succ] at ht; omega
                            have h1 := ihd ((t' + 1) / 2) hdiv
                            rw [natToBits]; simp only [List.length_cons]; omega
                  exact hlt2 (B + 2) m hlt
                have hne : natToBits m ≠ [] := by
                  obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
                  rw [natToBits]; simp
                have hdl : ∀ (u : Word), u ≠ [] → (dropLastWord u).length + 1 = u.length := by
                  intro u; induction u with
                  | nil => intro h; exact absurd rfl h
                  | cons a rest ihu =>
                      intro _
                      cases rest with
                      | nil => simp [dropLastWord]
                      | cons b bs =>
                          simp only [dropLastWord, List.length_cons]
                          have := ihu (by simp); simp only [List.length_cons] at this; omega
                have := hdl (natToBits m) hne; omega
            | false =>
                simp only [he, hvb, Bool.false_eq_true, ↓reduceIte, incWord_natToBits] at h0
                exact ih (m + 1) (by omega) (by omega) h0
  exact haux (2 ^ (B + 1)) 1 (by omega) (by omega) (by simpa [firstValidWit, natToBits] using h)

/-- Both halves of `unzipBits w` have length at most `w.length`. -/
theorem unzipBits_length_le (w : Word) :
    (unzipBits w).1.length ≤ w.length ∧ (unzipBits w).2.length ≤ w.length := by
  have haux : ∀ n (u : Word), u.length ≤ n →
      (unzipBits u).1.length ≤ u.length ∧ (unzipBits u).2.length ≤ u.length := by
    intro n; induction n with
    | zero => intro u hu; cases u with | nil => simp [unzipBits] | cons _ _ => simp at hu
    | succ k ih =>
        intro u hu
        match u with
        | [] => simp [unzipBits]
        | [_] => simp [unzipBits]
        | a :: b :: rest =>
            have h1 := ih rest (by simp at hu; omega)
            simp only [unzipBits, List.length_cons]; omega
  exact haux w.length w (le_refl _)

/-- Pure stage-step function for the unconditional `EEXP` separation of `≤_m^{SN}` from `≤_{1-tt}^p`:
unzips `eBits` into `(cV, rest)` and `cO = (unzipBits rest).1`, runs bounded witness search
`firstValidWit cV s B`, simulates `decodeProg (bitsToNat cO)` on `pairWord s w*` for `B` steps to
obtain target `y`, and records `(s, evalHist h y)`. -/
def snManyOneStepFn (eBits s : Word) (B : Nat) (h : List (Word × Bool)) : Word × Bool :=
  let uv := unzipBits eBits
  let cO := (unzipBits uv.2).1
  let y :=
    match firstValidWit uv.1 s B with
    | none => []
    | some w =>
        match evalProg B (decodeProg (bitsToNat cO)) emptyOracle [pairWord s w] with
        | some (v, _) => v
        | none => []
  (s, evalHist h y)

/-- Oracle-free program implementing `snManyOneStepFn`. -/
def snManyOneStepProg : OracleProg :=
  .letE (.letE (.fstE (.fstE (.var 0))) (clampVars 1 unzipBitsProg))
    (.letE (.fstE (.letE (.sndE (.var 0)) (clampVars 1 unzipBitsProg)))
      (.letE (.letE (.pairE (.pairE (.fstE (.var 1)) (.fstE (.sndE (.var 2))))
            (.sndE (.fstE (.var 2)))) (clampVars 1 firstWitProg))
        (.letE
          (.ite (.var 0)
            (.letE (.simProg (.var 1)
                (.pairE (.sndE (.fstE (.var 3))) (.unary .tailW (.var 0)))
                (.fstE (.sndE (.var 3))))
              (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
            (.const []))
          (.pairE (.sndE (.fstE (.var 4)))
            (.letE (.pairE (.var 0) (.sndE (.sndE (.var 4)))) (clampVars 1 evalHistProg))))))

/-- `snManyOneStepProg` is oracle-free. -/
theorem snManyOneStepProg_oracleFree : OracleFree snManyOneStepProg := by
  simp only [snManyOneStepProg, OracleFree,
    clampVars_oracleFree _ _ unzipBitsProg_oracleFree,
    clampVars_oracleFree _ _ firstWitProg_oracleFree,
    clampVars_oracleFree _ _ evalHistProg_oracleFree, and_self]

/-- Unconditional `InEEXP` diagonal language `bDiag` separating `≤_m^{SN}` from `≤_{1-tt}^p`. -/
def bDiag : Lang := genLang snManyOneStepFn

/-- `bDiag` is infinite and co-infinite (`true` on `false :: false :: _`, `false` on
`false :: true :: _`). -/
theorem bDiag_nontrivial :
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ bDiag w = true) ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ bDiag w = false) := by
  have hnon : ∀ (b : Bool) (r : Word) (e : Nat),
      (false :: b :: r) ≠ (snManyOneStepFn (natToBits e) (stageWord e)
        (2 ^ stageLen e) (genHist snManyOneStepFn e)).1 := by
    intro b r e heq
    simp only [snManyOneStepFn, stageWord] at heq
    have hpos : 0 < stageLen e := by have := add_le_stageLen e; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : stageLen e ≠ 0)
    rw [hm, List.replicate_succ] at heq; cases heq
  have hinj : ∀ e₁ e₂, e₁ ≠ e₂ →
      (snManyOneStepFn (natToBits e₁) (stageWord e₁) (2 ^ stageLen e₁)
        (genHist snManyOneStepFn e₁)).1 ≠
      (snManyOneStepFn (natToBits e₂) (stageWord e₂) (2 ^ stageLen e₂)
        (genHist snManyOneStepFn e₂)).1 :=
    fun e₁ e₂ hne h => hne (stageWord_inj h)
  refine ⟨fun n => ⟨false :: false :: List.replicate n false, by simp; omega, ?_⟩,
    fun n => ⟨false :: true :: List.replicate n false, by simp; omega, ?_⟩⟩
  · rw [bDiag, genLang_nonKey snManyOneStepFn hinj (hnon false _)]; rfl
  · rw [bDiag, genLang_nonKey snManyOneStepFn hinj (hnon true _)]; rfl

private theorem bDiag_step_eval_aux (n B P H : Nat)
    (hB : B = 2 ^ n) (hP : P = 2 ^ (B + 1)) (hH : H = (n + 1) * (4 * n + 8)) :
    let Q := 16 * (B + 2) * (B + 2) + 80 * (B + 2) + 220
    let Fst := P * Q + (H + 1) * (12 * (H + 2 * B + 2 * n + 10) + 70) +
      80 * B + 60 * (n + 2) ^ 2 + 900
    ∀ e, stageLen e ≤ n →
      let entry := snManyOneStepFn (natToBits e) (stageWord e) (2 ^ stageLen e)
        (genHist snManyOneStepFn e)
      ∃ s, s ≤ Fst ∧
        evalProg Fst snManyOneStepProg emptyOracle
          [pairWord (pairWord (natToBits e) (stageWord e))
            (pairWord (List.replicate (2 ^ stageLen e) true)
              (encStageHist (genHist snManyOneStepFn e)))] =
          some (pairWord entry.1 [entry.2], s) := by
  intro Q Fst e hle
  let eb := natToBits e
  let sw := stageWord e
  let B' := 2 ^ stageLen e
  let bud := List.replicate B' true
  let h := genHist snManyOneStepFn e
  let hE := encStageHist h
  let z0 := pairWord (pairWord eb sw) (pairWord bud hE)
  have hB'_le : B' ≤ B := by rw [hB]; exact Nat.pow_le_pow_right (by decide) hle
  have hB'_pos : 1 ≤ B' := Nat.one_le_pow _ _ (by decide)
  have hsw_len : sw.length = stageLen e := by simp [sw, stageWord]
  have hsw_le_B' : sw.length ≤ B' := by rw [hsw_len]; exact le_of_lt (Nat.lt_two_pow_self)
  have heb_le_n : eb.length ≤ n + 1 := by
    have h1 := natToBits_length_le e; have h2 := add_le_stageLen e
    dsimp only [eb]; omega
  have heb_le_B' : eb.length ≤ B' := by
    have h1 := natToBits_length_le e; have h2 := add_le_stageLen e
    have h3 : stageLen e < 2 ^ stageLen e := Nat.lt_two_pow_self
    dsimp only [eb, B']; omega
  have hhE_le : hE.length ≤ H := by
    have h1 := encStageHist_genHist_length_le snManyOneStepFn e n (fun e' he' => by
      simp only [snManyOneStepFn, stageWord, List.length_replicate]
      exact le_trans (le_of_lt (stageLen_strictMono he')) hle)
    have h2 : e ≤ n := by have := add_le_stageLen e; omega
    rw [hH]; exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
  -- 1. First unzip `eb` -> `(cV, rest)`
  have heb0 : evalProg 3 (.fstE (.fstE (.var 0))) emptyOracle [z0] = some (eb, 3) := by
    have u := evalProg_unary_of (op := .fstW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z0]) (by omega)
    simpa [z0, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
  rcases evalProg_unzipBits eb [] with ⟨sU, _, hU⟩
  have hU' : evalProg ((eb.length + 1) * (8 * eb.length + 48)) (clampVars 1 unzipBitsProg)
      emptyOracle (eb :: [z0]) = some (pairWord (unzipBits eb).1 (unzipBits eb).2, sU) := by
    rw [evalProg_clamp1_cons]; exact hU
  have hletU := evalProg_letE_of (f := (n + 2) * (8 * n + 60) + 10) heb0 hU'
    (by have := Nat.mul_le_mul (show eb.length + 1 ≤ n + 2 by omega)
          (show 8 * eb.length + 48 ≤ 8 * n + 60 by omega); omega)
  let cV := (unzipBits eb).1
  let rest := (unzipBits eb).2
  have hcV_le : cV.length ≤ B' := le_trans (unzipBits_length_le eb).1 heb_le_B'
  have hrest_le_n : rest.length ≤ n + 1 := le_trans (unzipBits_length_le eb).2 heb_le_n
  let e1 := pairWord cV rest :: [z0]
  -- 2. Second unzip `rest` -> `cO = (unzipBits rest).1`
  have hrest1 : evalProg 2 (.sndE (.var 0)) emptyOracle e1 = some (rest, 2) := by
    simpa [e1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle e1) (by omega)
  rcases evalProg_unzipBits rest [] with ⟨sU2, _, hU2⟩
  have hU2' : evalProg ((rest.length + 1) * (8 * rest.length + 48)) (clampVars 1 unzipBitsProg)
      emptyOracle (rest :: e1) = some (pairWord (unzipBits rest).1 (unzipBits rest).2, sU2) := by
    rw [evalProg_clamp1_cons]; exact hU2
  have hletU2 := evalProg_letE_of (f := (n + 2) * (8 * n + 60) + 10) hrest1 hU2'
    (by have := Nat.mul_le_mul (show rest.length + 1 ≤ n + 2 by omega)
          (show 8 * rest.length + 48 ≤ 8 * n + 60 by omega); omega)
  have hcO1 := evalProg_unary_of (op := .fstW) (f := (n + 2) * (8 * n + 60) + 12) hletU2 (by omega)
  simp only [evalUnaryOp, fstWord_pairWord] at hcO1
  let cO := (unzipBits rest).1
  let e1b := cO :: e1
  -- 3. Call `firstWitProg`
  have hcV1 : evalProg 2 (.fstE (.var 1)) emptyOracle e1b = some (cV, 2) := by
    simpa [e1b, e1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1b) (by omega)
  have hbud1 : evalProg 3 (.fstE (.sndE (.var 2))) emptyOracle e1b = some (bud, 3) := by
    have u := evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e1b) (by omega)
    simpa [e1b, e1, z0, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
  have hsw1 : evalProg 3 (.sndE (.fstE (.var 2))) emptyOracle e1b = some (sw, 3) := by
    have u := evalProg_unary_of (op := .fstW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e1b) (by omega)
    simpa [e1b, e1, z0, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
  have hprCB := evalProg_binary_of (op := .pairW) (f := 3 * B + 12) hcV1 hbud1
    (by simp [binOpCost, bud]; omega)
  have hprFW := evalProg_binary_of (op := .pairW) (f := 9 * B + n + 30) hprCB hsw1
    (by simp [binOpCost, evalBinOp, pairWord_length, bud]; omega)
  rcases evalProg_firstWit cV sw B' [] hcV_le hsw_le_B' hB'_pos with ⟨sFW, _, hFW⟩
  have hFW_mono : 2 ^ (B' + 1) * (16 * (B' + 2) * (B' + 2) + 80 * (B' + 2) + 220) +
      40 * (B' + 2) + 20 ≤ P * Q + 40 * (B + 2) + 20 := by
    have hp : 2 ^ (B' + 1) ≤ P := by rw [hP]; exact Nat.pow_le_pow_right (by decide) (by omega)
    have hq : 16 * (B' + 2) * (B' + 2) + 80 * (B' + 2) + 220 ≤ Q := by dsimp only [Q]; nlinarith
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hp hq) (by omega)) 20
  have hFW' : evalProg (P * Q + 40 * (B + 2) + 20) (clampVars 1 firstWitProg) emptyOracle
      (pairWord (pairWord cV bud) sw :: e1b) =
      some (match firstValidWit cV sw B' with | none => [] | some w => true :: w, sFW) := by
    rw [evalProg_clamp1_cons]
    exact evalProg_mono hFW_mono hFW
  have hletFW := evalProg_letE_of (f := P * Q + 50 * B + n + 140)
    (by simpa [evalBinOp] using hprFW) hFW' (by omega)
  let fwOut := match firstValidWit cV sw B' with | none => [] | some w => true :: w
  let e2 := fwOut :: e1b
  -- 4. Evaluate target `y`
  let y : Word :=
    match firstValidWit cV sw B' with
    | none => []
    | some w =>
        match evalProg B' (decodeProg (bitsToNat cO)) emptyOracle [pairWord sw w] with
        | some (v, _) => v
        | none => []
  have hy_eval : ∃ sY, y.length ≤ 2 * B + 2 * n + 4 ∧
      evalProg (10 * B + 2 * n + 40)
        (.ite (.var 0)
          (.letE (.simProg (.var 1)
              (.pairE (.sndE (.fstE (.var 3))) (.unary .tailW (.var 0)))
              (.fstE (.sndE (.var 3))))
            (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
          (.const []))
        emptyOracle e2 = some (y, sY) := by
    have hfw2 : evalProg 1 (.var 0) emptyOracle e2 = some (fwOut, 1) := by
      simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
    cases hfw : firstValidWit cV sw B' with
    | none =>
        have hi := evalProg_ite_of (f := 10 * B + 2 * n + 40)
          (t := .letE (.simProg (.var 1)
              (.pairE (.sndE (.fstE (.var 3))) (.unary .tailW (.var 0)))
              (.fstE (.sndE (.var 3))))
            (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
          (by simpa [fwOut, hfw] using hfw2)
          (by simpa [wordToBool] using
            evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e2)
          (by omega)
        exact ⟨_, by simp [y, hfw], by simpa [y, hfw] using hi⟩
    | some w =>
        have hw_le : w.length ≤ B' + 1 := firstValidWit_length_le cV sw B' hfw
        have hcO2 : evalProg 1 (.var 1) emptyOracle e2 = some (cO, 1) := by
          simpa [e2, e1b] using evalProg_var_of (f := 1) (by omega) 1 emptyOracle e2
        have hsw2 : evalProg 3 (.sndE (.fstE (.var 3))) emptyOracle e2 = some (sw, 3) := by
          have u := evalProg_unary_of (op := .fstW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e2) (by omega)
          simpa [e2, e1b, e1, z0, evalUnaryOp] using
            evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
        have hbud2 : evalProg 3 (.fstE (.sndE (.var 3))) emptyOracle e2 = some (bud, 3) := by
          have u := evalProg_unary_of (op := .sndW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 3 emptyOracle e2) (by omega)
          simpa [e2, e1b, e1, z0, evalUnaryOp] using
            evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
        have htl2 : evalProg 2 (.unary .tailW (.var 0)) emptyOracle e2 = some (w, 2) := by
          simpa [fwOut, hfw, evalUnaryOp] using
            evalProg_unary_of (op := .tailW) (f := 2) hfw2 (by omega)
        have hprSW := evalProg_binary_of (op := .pairW) (f := 2 * n + B + 14) hsw2 htl2
          (by simp [binOpCost]; omega)
        have hsim := evalProg_simProg_of (f := 3 * B + 2 * n + 24) hcO2
          (by simpa [evalBinOp] using hprSW) hbud2 (by simp [bud]; omega)
        have hbl : bud.length = B' := by simp [bud]
        rw [hbl] at hsim
        cases he : evalProg B' (decodeProg (bitsToNat cO)) emptyOracle [pairWord sw w] with
        | none =>
            rw [he] at hsim; dsimp only at hsim
            let e3 := [] :: e2
            have hv03 : evalProg 1 (.var 0) emptyOracle e3 = some ([], 1) := by
              simpa [e3] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e3
            have hi3 := evalProg_ite_of (f := 6) (t := .unary .tailW (.var 0)) hv03
              (by simpa [wordToBool] using
                evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e3)
              (by omega)
            have hlet3 := evalProg_letE_of (f := 3 * B + 2 * n + 32) hsim hi3 (by omega)
            have hi2 := evalProg_ite_of (f := 10 * B + 2 * n + 40) (f' := .const [])
              (by simpa [fwOut, hfw] using hfw2) (by simpa [wordToBool] using hlet3) (by omega)
            exact ⟨_, by simp [y, hfw, he], by simpa [y, hfw, he] using hi2⟩
        | some pr =>
            rcases pr with ⟨v, sV⟩
            rw [he] at hsim; dsimp only at hsim
            have hv_len : v.length ≤ 2 * B + 2 * n + 4 := by
              have h1 := evalProg_length_le he
              have h2 := (evalProg_steps_le_fuel he).2
              simp only [maxEnv, Nat.max_zero, pairWord_length] at h1
              omega
            let e3 := (true :: v) :: e2
            have hv03 : evalProg 1 (.var 0) emptyOracle e3 = some (true :: v, 1) := by
              simpa [e3] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e3
            have htl3 := evalProg_unary_of (op := .tailW) (f := 2) hv03 (by omega)
            have hi3 := evalProg_ite_of (f := 6) (f' := .const []) hv03
              (by simpa [wordToBool, evalUnaryOp] using htl3) (by omega)
            have hlet3 := evalProg_letE_of (f := 3 * B + 2 * n + 32) hsim hi3 (by omega)
            have hi2 := evalProg_ite_of (f := 10 * B + 2 * n + 40) (f' := .const [])
              (by simpa [fwOut, hfw] using hfw2) (by simpa [wordToBool] using hlet3) (by omega)
            exact ⟨_, by simpa [y, hfw, he] using hv_len, by simpa [y, hfw, he] using hi2⟩
  rcases hy_eval with ⟨sY, hy_len, hY⟩
  let e3 := y :: e2
  have hsw3 : evalProg 3 (.sndE (.fstE (.var 4))) emptyOracle e3 = some (sw, 3) := by
    have u := evalProg_unary_of (op := .fstW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 4 emptyOracle e3) (by omega)
    simpa [e3, e2, e1b, e1, z0, evalUnaryOp] using
      evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
  have hy3 : evalProg 1 (.var 0) emptyOracle e3 = some (y, 1) := by
    simpa [e3] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e3
  have hh3 : evalProg 3 (.sndE (.sndE (.var 4))) emptyOracle e3 = some (hE, 3) := by
    have u := evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 4 emptyOracle e3) (by omega)
    simpa [e3, e2, e1b, e1, z0, evalUnaryOp] using
      evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
  have hprYH := evalProg_binary_of (op := .pairW) (f := 4 * B + 4 * n + H + 20) hy3 hh3
    (by simp [binOpCost]; omega)
  rcases evalProg_evalHist h y [] with ⟨sEH, _, hEH⟩
  let R := (H + 1) * (12 * (H + 2 * B + 2 * n + 10) + 70)
  have hEH_mono : (hE.length + 1) * (12 * (hE.length + y.length) + 70) + 4 * y.length + 60 ≤
      R + 8 * B + 8 * n + 100 := by
    have hm := Nat.mul_le_mul (show hE.length + 1 ≤ H + 1 by omega)
      (show 12 * (hE.length + y.length) + 70 ≤ 12 * (H + 2 * B + 2 * n + 10) + 70 by omega)
    dsimp only [R]; omega
  have hEH' : evalProg (R + 8 * B + 8 * n + 100)
      (clampVars 1 evalHistProg) emptyOracle (pairWord y hE :: e3) = some ([evalHist h y], sEH) := by
    rw [evalProg_clamp1_cons]
    exact evalProg_mono hEH_mono hEH
  have hletEH := evalProg_letE_of (f := R + 12 * B + 12 * n + H + 130)
    (by simpa [evalBinOp] using hprYH) hEH' (by omega)
  have hprOut := evalProg_binary_of (op := .pairW) (f := R + 12 * B + 14 * n + H + 145)
    hsw3 hletEH (by simp [binOpCost]; omega)
  have hlet3 := evalProg_letE_of (f := R + 22 * B + 16 * n + H + 190) hY hprOut (by omega)
  have hlet2 := evalProg_letE_of (f := P * Q + R + 72 * B + 17 * n + H + 340) hletFW hlet3 (by
    have h1 : (P * Q + 50 * B + n + 140) + (R + 22 * B + 16 * n + H + 190) + 1 =
        (P * Q + R) + (72 * B + 17 * n + H + 331) := by ring
    have h2 : P * Q + R + 72 * B + 17 * n + H + 340 =
        (P * Q + R) + (72 * B + 17 * n + H + 340) := by ring
    rw [h1, h2]; exact Nat.add_le_add_left (by omega) _)
  have hlet1b := evalProg_letE_of
    (f := P * Q + R + 72 * B + 17 * n + H + (n + 2) * (8 * n + 60) + 360) hcO1 hlet2 (by
      have h1 : ((n + 2) * (8 * n + 60) + 12) + (P * Q + R + 72 * B + 17 * n + H + 340) + 1 =
          (P * Q + R) + (72 * B + 17 * n + H + (n + 2) * (8 * n + 60) + 353) := by ring
      have h2 : P * Q + R + 72 * B + 17 * n + H + (n + 2) * (8 * n + 60) + 360 =
          (P * Q + R) + (72 * B + 17 * n + H + (n + 2) * (8 * n + 60) + 360) := by ring
      rw [h1, h2]; exact Nat.add_le_add_left (by omega) _)
  have hres := evalProg_letE_of (f := Fst) hletU hlet1b (by
    have hU2_le : 2 * ((n + 2) * (8 * n + 60)) + 17 * n ≤ 48 * (n + 2) ^ 2 + 120 := by nlinarith
    have hH_le : H ≤ 8 * (n + 2) ^ 2 := by rw [hH]; nlinarith
    have h1 : ((n + 2) * (8 * n + 60) + 10) +
        (P * Q + R + 72 * B + 17 * n + H + (n + 2) * (8 * n + 60) + 360) + 1 =
        (P * Q + R) + (72 * B + 2 * ((n + 2) * (8 * n + 60)) + 17 * n + H + 371) := by ring
    have h2 : Fst = (P * Q + R) + (80 * B + 60 * (n + 2) ^ 2 + 900) := by
      dsimp only [Fst, R]; ring
    rw [h1, h2]; exact Nat.add_le_add_left (by omega) _)
  exact ⟨_, (evalProg_steps_le_fuel hres).2,
    by simpa [snManyOneStepProg, snManyOneStepFn, evalBinOp, y, cV, cO, rest, eb, sw, B', h] using
      hres⟩

private theorem bDiag_dom_aux (n B P H : Nat)
    (hB : B = 2 ^ n) (hP : P = 2 ^ (B + 1)) (hH : H = (n + 1) * (4 * n + 8)) :
    let Q := 16 * (B + 2) * (B + 2) + 80 * (B + 2) + 220
    let Fst := P * Q + (H + 1) * (12 * (H + 2 * B + 2 * n + 10) + 70) +
      80 * B + 60 * (n + 2) ^ 2 + 900
    (n + 1) * (Fst + 60 * B + 30 * (n + 2) * (n + 2) + 20 * H + 30 * n + 800) +
      (H + 1) * (12 * (H + n) + 70) + 12 * H + 12 * n + 300 ≤
      4000 * P * (B + 4) ^ 4 + 400000 * (n + 2) ^ 5 := by
  intro Q Fst
  have hnb : n + 2 ≤ B + 4 := by
    have := Nat.lt_two_pow_self (n := n); rw [hB]; omega
  have hH_le : H ≤ 8 * (n + 2) * (n + 2) := by rw [hH]; nlinarith
  have hH1 : H + 1 ≤ 9 * (B + 4) * (B + 4) := by nlinarith
  have h16 : Q ≤ 320 * (B + 4) ^ 2 := by dsimp only [Q]; nlinarith
  have hterm1 : (n + 1) * (P * Q) ≤ 320 * P * (B + 4) ^ 4 := by
    have h1a : P * Q ≤ P * (320 * (B + 4) ^ 2) := Nat.mul_le_mul_left P h16
    have h1b := Nat.mul_le_mul (show n + 1 ≤ B + 4 by omega) h1a
    have h1c : (B + 4) * (P * (320 * (B + 4) ^ 2)) = 320 * P * (B + 4) ^ 3 := by ring
    have h1d : (B + 4) ^ 3 ≤ (B + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    calc (n + 1) * (P * Q) ≤ 320 * P * (B + 4) ^ 3 := by rw [← h1c]; exact h1b
      _ ≤ 320 * P * (B + 4) ^ 4 := Nat.mul_le_mul_left (320 * P) h1d
  have hrest_step : (H + 1) * (12 * (H + 2 * B + 2 * n + 10) + 70) + 140 * B +
      90 * (n + 2) * (n + 2) + 20 * H + 30 * n + 1700 ≤ 3000 * (B + 4) ^ 4 := by
    have hsec : 12 * (H + 2 * B + 2 * n + 10) + 70 ≤ 220 * (B + 4) ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul hH1 hsec
    have hmul_eq : 9 * (B + 4) * (B + 4) * (220 * (B + 4) ^ 2) = 1980 * (B + 4) ^ 4 := by ring
    have hb2 : (B + 4) ^ 2 ≤ (B + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hb1 : B + 4 ≤ (B + 4) ^ 4 := by
      calc B + 4 = (B + 4) ^ 1 := by simp
        _ ≤ (B + 4) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hterm2 : (n + 1) * ((H + 1) * (12 * (H + 2 * B + 2 * n + 10) + 70) + 140 * B +
      90 * (n + 2) * (n + 2) + 20 * H + 30 * n + 1700) ≤ 3000 * P * (B + 4) ^ 4 := by
    have hnb2 : n + 1 ≤ P := by
      have hlt1 : n < 2 ^ n := Nat.lt_two_pow_self
      have hlt2 : B < 2 ^ B := Nat.lt_two_pow_self
      have hsucc : P = 2 * 2 ^ B := by rw [hP, Nat.pow_succ]; ring
      rw [hB] at hlt2 hsucc; omega
    have hmul := Nat.mul_le_mul hnb2 hrest_step
    have heq : P * (3000 * (B + 4) ^ 4) = 3000 * P * (B + 4) ^ 4 := by ring
    rw [← heq]; exact hmul
  have htail : (H + 1) * (12 * (H + n) + 70) + 12 * H + 12 * n + 300 ≤
      400000 * (n + 2) ^ 5 := by
    have hH1n : H + 1 ≤ 9 * (n + 2) ^ 2 := by nlinarith
    have hsecn : 12 * (H + n) + 70 ≤ 220 * (n + 2) ^ 2 := by nlinarith
    have hmul := Nat.mul_le_mul hH1n hsecn
    have heq : 9 * (n + 2) ^ 2 * (220 * (n + 2) ^ 2) = 1980 * (n + 2) ^ 4 := by ring
    have hp4 : (n + 2) ^ 4 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have hp2 : (n + 2) ^ 2 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have hp1 : n + 2 ≤ (n + 2) ^ 5 := by
      calc n + 2 = (n + 2) ^ 1 := by simp
        _ ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    nlinarith
  have hsplit : (n + 1) * (Fst + 60 * B + 30 * (n + 2) * (n + 2) + 20 * H + 30 * n + 800) +
      (H + 1) * (12 * (H + n) + 70) + 12 * H + 12 * n + 300 =
      ((n + 1) * (P * Q) +
       (n + 1) * ((H + 1) * (12 * (H + 2 * B + 2 * n + 10) + 70) + 140 * B +
         90 * (n + 2) * (n + 2) + 20 * H + 30 * n + 1700)) +
      ((H + 1) * (12 * (H + n) + 70) + 12 * H + 12 * n + 300) := by
    dsimp only [Fst]; ring
  rw [hsplit]
  have hsum : 320 * P * (B + 4) ^ 4 + 3000 * P * (B + 4) ^ 4 ≤ 4000 * P * (B + 4) ^ 4 := by
    have : 320 * P * (B + 4) ^ 4 + 3000 * P * (B + 4) ^ 4 = 3320 * (P * (B + 4) ^ 4) := by ring
    have : 4000 * P * (B + 4) ^ 4 = 4000 * (P * (B + 4) ^ 4) := by ring
    nlinarith
  exact Nat.add_le_add (le_trans (Nat.add_le_add hterm1 hterm2) hsum) htail

/-- `bDiag` belongs to `InEEXP = DTIME(2^{2^{O(n)}})`. -/
theorem bDiag_inEEXP : InEEXP bDiag := by
  rcases eexp_dom_of_pow2_pow2 4000 400000 with ⟨eb, heb⟩
  refine ⟨runHistProg snManyOneStepProg, eb, runHistProg_oracleFree snManyOneStepProg_oracleFree,
    fun x => ?_⟩
  let n := x.length
  let B := 2 ^ n
  let P := 2 ^ (B + 1)
  let H := (n + 1) * (4 * n + 8)
  let Q := 16 * (B + 2) * (B + 2) + 80 * (B + 2) + 220
  let Fst := P * Q + (H + 1) * (12 * (H + 2 * B + 2 * n + 10) + 70) +
    80 * B + 60 * (n + 2) ^ 2 + 900
  rcases evalProg_runHist snManyOneStepProg snManyOneStepFn x n Fst
    (fun e hle => by simpa [snManyOneStepFn, stageWord] using hle)
    (bDiag_step_eval_aux n B P H rfl rfl rfl) with ⟨s, _, hrun⟩
  have hdom := le_trans (bDiag_dom_aux n B P H rfl rfl rfl) (heb n)
  exact ⟨[bDiag x], s, evalProg_mono hdom hrun, by cases bDiag x <;> rfl⟩

/-- **Flagship Theorem 3A (Long 1982, Theorem 3.2 — sharpened to `EEXP`):**
There exists a nontrivial infinite and co-infinite language `bDiag ∈ InEEXP = DTIME(2^{2^{O(n)}})`
such that `bDiag^c ≤_{1-tt}^p bDiag` (hence `bDiag^c ≤_{1-tt}^{SN} bDiag`, `bDiag^c ≤_{tt}^{SN} bDiag`,
and `bDiag^c ≤_T^{SN} bDiag`) while `¬ (bDiag^c ≤_m^{SN} bDiag)`. -/
theorem long82_EEXP_sn_manyOne_strict_lt_1tt :
    InEEXP bDiag ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ bDiag w = true) ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ bDiag w = false) ∧
    PolyBttRed 1 (compLang bDiag) bDiag ∧
    SNTruthTableRed (compLang bDiag) bDiag ∧
    SNTuringRed (compLang bDiag) bDiag ∧
    ¬ SNManyOneRed (compLang bDiag) bDiag := by
  have h1tt := polyBtt1_comp bDiag
  have hsnTT := snBtt_imp_snTruthTable (polyBtt_imp_snBtt h1tt)
  have hsnT := snTruthTable_imp_snTuring hsnTT
  refine ⟨bDiag_inEEXP, bDiag_nontrivial.1, bDiag_nontrivial.2, h1tt, hsnTT, hsnT, ?_⟩
  rintro ⟨vp, ofn, pbW, hvp, hofn, htot, hcon⟩
  -- Gate `vp` with witness-length check `snd.length ≤ pbW.eval fst.length`
  have hvp' : InP (fun z => vp z && decide ((sndWord z).length ≤ pbW.eval (fstWord z).length)) :=
    inP_and hvp (inP_snd_length_le_polyBound pbW)
  rcases hvp' with ⟨pV, pbV, hofV, hdecV⟩
  rcases hofn with ⟨pO, pbO, hofO, hcompO⟩
  let pbAll : PolyBound :=
    ((pbW.add (pbV.comp (PolyBound.linear 2 |>.add pbW))).add
      (pbO.comp (PolyBound.linear 2 |>.add pbW))).add (PolyBound.linear 4)
  rcases polyBound_eventually_le_pow2 pbAll with ⟨n0, hn0⟩
  rcases exists_index_pair (encodeProg pV) (encodeProg pO) n0 with ⟨e, he_ge, he1, he2⟩
  let N := stageLen e
  let s := stageWord e
  have hN_ge : n0 ≤ N := le_trans he_ge (by have := add_le_stageLen e; omega)
  have hN_pow : pbAll.eval N ≤ 2 ^ N := hn0 N hN_ge
  have hs_len : s.length = N := by simp [s, N, stageWord]
  -- By totality, there is a valid witness `w0` of length `≤ pbW.eval N`
  rcases htot s with ⟨w0, hw0, hvp0⟩
  have hpbW_le : pbW.eval N ≤ 2 ^ N := by
    have h1 := pbW.le_add (pbV.comp ((PolyBound.linear 2).add pbW)) N
    have h2 := (pbW.add (pbV.comp ((PolyBound.linear 2).add pbW))).le_add
      (pbO.comp ((PolyBound.linear 2).add pbW)) N
    have h3 := ((pbW.add (pbV.comp ((PolyBound.linear 2).add pbW))).add
      (pbO.comp ((PolyBound.linear 2).add pbW))).le_add (PolyBound.linear 4) N
    dsimp only [pbAll] at hN_pow; omega
  have hw0_le_B : w0.length ≤ 2 ^ N := le_trans (by simpa [hs_len] using hw0) hpbW_le
  have hpw_len : (pairWord s w0).length ≤ ((PolyBound.linear 2).add pbW).eval N := by
    rw [pairWord_length, hs_len]
    have hlin := (PolyBound.linear 2).le_add pbW N
    simp only [PolyBound.eval_linear] at hlin
    rw [hs_len] at hw0; omega
  have hpbV_le : pbV.eval (pairWord s w0).length ≤ 2 ^ N := by
    have h1 := pbV.eval_mono hpw_len
    have h2 := PolyBound.le_comp pbV ((PolyBound.linear 2).add pbW) N
    have h3 := pbW.le_add (pbV.comp ((PolyBound.linear 2).add pbW)) N
    have h4 := (pbW.add (pbV.comp ((PolyBound.linear 2).add pbW))).le_add
      (pbO.comp ((PolyBound.linear 2).add pbW)) N
    have h5 := ((pbW.add (pbV.comp ((PolyBound.linear 2).add pbW))).add
      (pbO.comp ((PolyBound.linear 2).add pbW))).le_add (PolyBound.linear 4) N
    dsimp only [pbAll] at hN_pow; omega
  rcases hdecV (pairWord s w0) with ⟨v0, s0, he0, hv0⟩
  have hv0_t : wordToBool v0 = true := by
    rw [hv0]; simp only [hvp0, Bool.true_and, fstWord_pairWord, sndWord_pairWord,
      decide_eq_true_eq]
    exact hw0
  have hdec_pV : decodeProg (bitsToNat (unzipBits (natToBits e)).1) = pV := by
    rw [he1, decodeProg_encodeProg]
  have hdec_pO : decodeProg (bitsToNat (unzipBits (unzipBits (natToBits e)).2).1) = pO := by
    rw [he2, decodeProg_encodeProg]
  have hex_w : ∃ wStar, firstValidWit (unzipBits (natToBits e)).1 s (2 ^ N) = some wStar := by
    apply firstValidWit_complete _ _ _ hw0_le_B
    refine ⟨v0, s0, ?_, hv0_t⟩
    rw [hdec_pV]; exact evalProg_mono hpbV_le he0
  rcases hex_w with ⟨wStar, hfwStar⟩
  -- Soundness of `wStar`
  rcases firstValidWitAux_sound _ _ _ _ _ _ hfwStar with ⟨vS, sS, heS, hvS⟩
  rw [hdec_pV] at heS
  rcases hdecV (pairWord s wStar) with ⟨vS', sS', heS', hvS'⟩
  have hveq : vS = vS' := (evalProg_det heS heS').1
  subst hveq
  have hboth : vp (pairWord s wStar) = true ∧ wStar.length ≤ pbW.eval N := by
    simpa only [hvS', fstWord_pairWord, sndWord_pairWord, hs_len, Bool.and_eq_true,
      decide_eq_true_eq] using hvS
  -- Evaluate `pO` on `pairWord s wStar` within `2 ^ N` steps
  have hpwS_len : (pairWord s wStar).length ≤ ((PolyBound.linear 2).add pbW).eval N := by
    rw [pairWord_length, hs_len]
    have hlin := (PolyBound.linear 2).le_add pbW N
    simp only [PolyBound.eval_linear] at hlin
    omega
  have hpbO_le : pbO.eval (pairWord s wStar).length ≤ 2 ^ N := by
    have h1 := pbO.eval_mono hpwS_len
    have h2 := PolyBound.le_comp pbO ((PolyBound.linear 2).add pbW) N
    have h3 := (pbW.add (pbV.comp ((PolyBound.linear 2).add pbW))).le_add
      (pbO.comp ((PolyBound.linear 2).add pbW)) N
    have h4 := ((pbW.add (pbV.comp ((PolyBound.linear 2).add pbW))).add
      (pbO.comp ((PolyBound.linear 2).add pbW))).le_add (PolyBound.linear 4) N
    dsimp only [pbAll] at hN_pow; omega
  rcases hcompO (pairWord s wStar) with ⟨sO, heO⟩
  have heO' : evalProg (2 ^ N) (decodeProg (bitsToNat (unzipBits (unzipBits (natToBits e)).2).1))
      emptyOracle [pairWord s wStar] = some (ofn (pairWord s wStar), sO) := by
    rw [hdec_pO]; exact evalProg_mono hpbO_le heO
  let y := ofn (pairWord s wStar)
  have hy_lt : y.length < stageLen (e + 1) := by
    have h1 := evalProg_length_le heO'
    have h2 := (evalProg_steps_le_fuel heO').2
    simp only [maxEnv, Nat.max_zero, pairWord_length, hs_len] at h1
    have hpw_le : 2 * N + 2 + wStar.length ≤ 2 * 2 ^ N + 2 * N + 2 := by omega
    have hst : stageLen (e + 1) = 4 * 2 ^ N := by
      simp only [stageLen, N]; rw [Nat.pow_add]; ring
    have hN2 : 2 ≤ N := by have := add_le_stageLen e; omega
    have h2N_ge : ∀ m, 2 ≤ m → 2 * m + 3 ≤ 2 * 2 ^ m := by
      intro m; induction m with
      | zero => intro h; omega
      | succ k ihk =>
          intro hm
          cases k with
          | zero => omega
          | succ k' =>
              cases k' with
              | zero => decide
              | succ k'' =>
                  have hprev := ihk (by omega)
                  have hpow : 2 * 2 ^ (k'' + 2 + 1) = 4 * 2 ^ (k'' + 2) := by
                    rw [Nat.pow_succ]; ring
                  omega
    have := h2N_ge N hN2
    dsimp only [y]; omega
  -- Stage `e` key value of `bDiag`
  have hlen_fn : ∀ e', stageLen e' ≤
      (snManyOneStepFn (natToBits e') (stageWord e') (2 ^ stageLen e')
        (genHist snManyOneStepFn e')).1.length := by
    intro e'; simp [snManyOneStepFn, stageWord]
  have hinj_fn : ∀ e₁ e₂, e₁ ≠ e₂ →
      (snManyOneStepFn (natToBits e₁) (stageWord e₁) (2 ^ stageLen e₁)
        (genHist snManyOneStepFn e₁)).1 ≠
      (snManyOneStepFn (natToBits e₂) (stageWord e₂) (2 ^ stageLen e₂)
        (genHist snManyOneStepFn e₂)).1 :=
    fun e₁ e₂ hne h => hne (stageWord_inj h)
  have hb_s : bDiag s = evalHist (genHist snManyOneStepFn e) y := by
    have hk := genLang_key_eq snManyOneStepFn hlen_fn hinj_fn e
    simpa [bDiag, snManyOneStepFn, hfwStar, heO', s, N, y] using hk
  have hcon_e : compLang bDiag s = bDiag y :=
    hcon s wStar (by simpa [hs_len] using hboth.2) hboth.1
  by_cases hys : y = s
  · rw [hys] at hcon_e; simp [compLang] at hcon_e
  · have hb_y : evalHist (genHist snManyOneStepFn e) y = bDiag y := by
      have hagree := evalHist_genHist_eq_genLang snManyOneStepFn hlen_fn hinj_fn
        (m := e + 1) hy_lt
      simp only [genHist, evalHist, lookupStageHist, snManyOneStepFn] at hagree
      have hne_s : (s == y) = false :=
        Bool.eq_false_iff.mpr fun h => hys (beq_iff_eq.mp h).symm
      simp only [s] at hne_s
      rw [hne_s] at hagree
      simpa [bDiag, evalHist] using hagree
    rw [hb_y] at hb_s
    simp only [compLang] at hcon_e
    rw [hb_s] at hcon_e
    cases bDiag y <;> simp at hcon_e

/-- Pure stage-step function for the unconditional deterministic `InE` separation of `≤_m^p` from
`≤_{1-tt}^p`: unzips `eBits` to obtain program code `cO`, simulates `decodeProg (bitsToNat cO)` on
`s` for `B` steps to obtain target `y`, and records `(s, evalHist h y)`. -/
def detManyOneStepFn (eBits s : Word) (B : Nat) (h : List (Word × Bool)) : Word × Bool :=
  let cO := (unzipBits eBits).1
  let y :=
    match evalProg B (decodeProg (bitsToNat cO)) emptyOracle [s] with
    | some (v, _) => v
    | none => []
  (s, evalHist h y)

/-- Oracle-free program implementing `detManyOneStepFn`. -/
def detManyOneStepProg : OracleProg :=
  .letE (.fstE (.letE (.fstE (.fstE (.var 0))) (clampVars 1 unzipBitsProg)))
    (.letE
      (.letE (.simProg (.var 0) (.sndE (.fstE (.var 1))) (.fstE (.sndE (.var 1))))
        (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
      (.pairE (.sndE (.fstE (.var 2)))
        (.letE (.pairE (.var 0) (.sndE (.sndE (.var 2)))) (clampVars 1 evalHistProg))))

/-- `detManyOneStepProg` is oracle-free. -/
theorem detManyOneStepProg_oracleFree : OracleFree detManyOneStepProg := by
  simp only [detManyOneStepProg, OracleFree,
    clampVars_oracleFree _ _ unzipBitsProg_oracleFree,
    clampVars_oracleFree _ _ evalHistProg_oracleFree, and_self]

/-- Unconditional `InE` diagonal language `bDetDiag` separating deterministic `≤_m^p` from
`≤_{1-tt}^p`. -/
def bDetDiag : Lang := genLang detManyOneStepFn

/-- `bDetDiag` is infinite and co-infinite. -/
theorem bDetDiag_nontrivial :
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ bDetDiag w = true) ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ bDetDiag w = false) := by
  have hnon : ∀ (b : Bool) (r : Word) (e : Nat),
      (false :: b :: r) ≠ (detManyOneStepFn (natToBits e) (stageWord e)
        (2 ^ stageLen e) (genHist detManyOneStepFn e)).1 := by
    intro b r e heq
    simp only [detManyOneStepFn, stageWord] at heq
    have hpos : 0 < stageLen e := by have := add_le_stageLen e; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : stageLen e ≠ 0)
    rw [hm, List.replicate_succ] at heq; cases heq
  have hinj : ∀ e₁ e₂, e₁ ≠ e₂ →
      (detManyOneStepFn (natToBits e₁) (stageWord e₁) (2 ^ stageLen e₁)
        (genHist detManyOneStepFn e₁)).1 ≠
      (detManyOneStepFn (natToBits e₂) (stageWord e₂) (2 ^ stageLen e₂)
        (genHist detManyOneStepFn e₂)).1 :=
    fun e₁ e₂ hne h => hne (stageWord_inj h)
  refine ⟨fun n => ⟨false :: false :: List.replicate n false, by simp; omega, ?_⟩,
    fun n => ⟨false :: true :: List.replicate n false, by simp; omega, ?_⟩⟩
  · rw [bDetDiag, genLang_nonKey detManyOneStepFn hinj (hnon false _)]; rfl
  · rw [bDetDiag, genLang_nonKey detManyOneStepFn hinj (hnon true _)]; rfl

/-- `bDetDiag` belongs to single-exponential time `InE = DTIME(2^{O(n)})`. -/
theorem bDetDiag_inE : InE bDetDiag := by
  have hFstep : ∀ (n : Nat),
      let H := (n + 1) * (4 * n + 8)
      let B := 2 ^ n
      let Fst := (H + 1) * (12 * (H + B + n + 4) + 70) + 20 * B + 40 * (n + 2) ^ 2 + 250
      ∀ e, stageLen e ≤ n →
        let entry := detManyOneStepFn (natToBits e) (stageWord e) (2 ^ stageLen e)
          (genHist detManyOneStepFn e)
        ∃ s, s ≤ Fst ∧
          evalProg Fst detManyOneStepProg emptyOracle
            [pairWord (pairWord (natToBits e) (stageWord e))
              (pairWord (List.replicate (2 ^ stageLen e) true)
                (encStageHist (genHist detManyOneStepFn e)))] =
            some (pairWord entry.1 [entry.2], s) := by
    intro n H B Fst e hle
    let eb := natToBits e
    let sw := stageWord e
    let B' := 2 ^ stageLen e
    let bud := List.replicate B' true
    let h := genHist detManyOneStepFn e
    let hE := encStageHist h
    let z0 := pairWord (pairWord eb sw) (pairWord bud hE)
    have hB'_le : B' ≤ B := Nat.pow_le_pow_right (by decide) hle
    have hsw_len : sw.length = stageLen e := by simp [sw, stageWord]
    have heb_le_n : eb.length ≤ n + 1 := by
      have h1 := natToBits_length_le e; have h2 := add_le_stageLen e
      dsimp only [eb]; omega
    have hhE_le : hE.length ≤ H := by
      have h1 := encStageHist_genHist_length_le detManyOneStepFn e n (fun e' he' => by
        simp only [detManyOneStepFn, stageWord, List.length_replicate]
        exact le_trans (le_of_lt (stageLen_strictMono he')) hle)
      have h2 : e ≤ n := by have := add_le_stageLen e; omega
      exact le_trans h1 (Nat.mul_le_mul_right _ (by omega))
    have heb0 : evalProg 3 (.fstE (.fstE (.var 0))) emptyOracle [z0] = some (eb, 3) := by
      have u := evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z0]) (by omega)
      simpa [z0, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
    rcases evalProg_unzipBits eb [] with ⟨sU, _, hU⟩
    have hU' : evalProg ((eb.length + 1) * (8 * eb.length + 48)) (clampVars 1 unzipBitsProg)
        emptyOracle (eb :: [z0]) = some (pairWord (unzipBits eb).1 (unzipBits eb).2, sU) := by
      rw [evalProg_clamp1_cons]; exact hU
    have hletU := evalProg_letE_of (f := (n + 2) * (8 * n + 60) + 10) heb0 hU'
      (by have := Nat.mul_le_mul (show eb.length + 1 ≤ n + 2 by omega)
            (show 8 * eb.length + 48 ≤ 8 * n + 60 by omega); omega)
    have hcO0 := evalProg_unary_of (op := .fstW) (f := (n + 2) * (8 * n + 60) + 12) hletU (by omega)
    simp only [evalUnaryOp, fstWord_pairWord] at hcO0
    let cO := (unzipBits eb).1
    let e1 := cO :: [z0]
    have hcO1 : evalProg 1 (.var 0) emptyOracle e1 = some (cO, 1) := by
      simpa [e1] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e1
    have hsw1 : evalProg 3 (.sndE (.fstE (.var 1))) emptyOracle e1 = some (sw, 3) := by
      have u := evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
      simpa [e1, z0, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
    have hbud1 : evalProg 3 (.fstE (.sndE (.var 1))) emptyOracle e1 = some (bud, 3) := by
      have u := evalProg_unary_of (op := .sndW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 1 emptyOracle e1) (by omega)
      simpa [e1, z0, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 3) u (by omega)
    have hsim := evalProg_simProg_of (f := B + 12) hcO1 hsw1 hbud1 (by simp [bud]; omega)
    have hbl : bud.length = B' := by simp [bud]
    rw [hbl] at hsim
    let y : Word :=
      match evalProg B' (decodeProg (bitsToNat cO)) emptyOracle [sw] with
      | some (v, _) => v
      | none => []
    have hy_eval : ∃ sY, y.length ≤ B + n ∧
        evalProg (B + 22)
          (.letE (.simProg (.var 0) (.sndE (.fstE (.var 1))) (.fstE (.sndE (.var 1))))
            (.ite (.var 0) (.unary .tailW (.var 0)) (.const [])))
          emptyOracle e1 = some (y, sY) := by
      cases he : evalProg B' (decodeProg (bitsToNat cO)) emptyOracle [sw] with
      | none =>
          rw [he] at hsim; dsimp only at hsim
          let e2 := [] :: e1
          have hv02 : evalProg 1 (.var 0) emptyOracle e2 = some ([], 1) := by
            simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
          have hi2 := evalProg_ite_of (f := 6) (t := .unary .tailW (.var 0)) hv02
            (by simpa [wordToBool] using
              evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle e2) (by omega)
          have hlet2 := evalProg_letE_of (f := B + 22) hsim hi2 (by omega)
          exact ⟨_, by simp [y, he], by simpa [y, he] using hlet2⟩
      | some pr =>
          rcases pr with ⟨v, sV⟩
          rw [he] at hsim; dsimp only at hsim
          have hv_len : v.length ≤ B + n := by
            have h1 := evalProg_length_le he
            have h2 := (evalProg_steps_le_fuel he).2
            simp only [maxEnv] at h1; omega
          let e2 := (true :: v) :: e1
          have hv02 : evalProg 1 (.var 0) emptyOracle e2 = some (true :: v, 1) := by
            simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
          have htl2 := evalProg_unary_of (op := .tailW) (f := 2) hv02 (by omega)
          have hi2 := evalProg_ite_of (f := 6) (f' := .const []) hv02
            (by simpa [wordToBool, evalUnaryOp] using htl2) (by omega)
          have hlet2 := evalProg_letE_of (f := B + 22) hsim hi2 (by omega)
          exact ⟨_, by simpa [y, he] using hv_len, by simpa [y, he] using hlet2⟩
    rcases hy_eval with ⟨sY, hy_len, hY⟩
    let e2 := y :: e1
    have hsw2 : evalProg 3 (.sndE (.fstE (.var 2))) emptyOracle e2 = some (sw, 3) := by
      have u := evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e2) (by omega)
      simpa [e2, e1, z0, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
    have hy2 : evalProg 1 (.var 0) emptyOracle e2 = some (y, 1) := by
      simpa [e2] using evalProg_var_of (f := 1) (by omega) 0 emptyOracle e2
    have hh2 : evalProg 3 (.sndE (.sndE (.var 2))) emptyOracle e2 = some (hE, 3) := by
      have u := evalProg_unary_of (op := .sndW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 2 emptyOracle e2) (by omega)
      simpa [e2, e1, z0, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 3) u (by omega)
    have hprYH := evalProg_binary_of (op := .pairW) (f := 2 * B + 2 * n + H + 14) hy2 hh2
      (by simp [binOpCost]; omega)
    rcases evalProg_evalHist h y [] with ⟨sEH, _, hEH⟩
    have hEH_mono : (hE.length + 1) * (12 * (hE.length + y.length) + 70) + 4 * y.length + 60 ≤
        (H + 1) * (12 * (H + B + n + 4) + 70) + 4 * B + 4 * n + 70 := by
      have hm := Nat.mul_le_mul (show hE.length + 1 ≤ H + 1 by omega)
        (show 12 * (hE.length + y.length) + 70 ≤ 12 * (H + B + n + 4) + 70 by omega)
      omega
    have hEH' : evalProg ((H + 1) * (12 * (H + B + n + 4) + 70) + 4 * B + 4 * n + 70)
        (clampVars 1 evalHistProg) emptyOracle (pairWord y hE :: e2) = some ([evalHist h y], sEH) := by
      rw [evalProg_clamp1_cons]
      exact evalProg_mono hEH_mono hEH
    have hletEH := evalProg_letE_of
      (f := (H + 1) * (12 * (H + B + n + 4) + 70) + 6 * B + 6 * n + H + 90)
      (by simpa [evalBinOp] using hprYH) hEH' (by omega)
    have hprOut := evalProg_binary_of (op := .pairW)
      (f := (H + 1) * (12 * (H + B + n + 4) + 70) + 6 * B + 8 * n + H + 104)
      hsw2 hletEH (by simp [binOpCost]; omega)
    have hlet2 := evalProg_letE_of
      (f := (H + 1) * (12 * (H + B + n + 4) + 70) + 7 * B + 8 * n + H + 132)
      hY hprOut (by omega)
    have hres := evalProg_letE_of (f := Fst) hcO0 hlet2 (by
      have hH_le : H ≤ 8 * (n + 2) ^ 2 := by dsimp only [H]; nlinarith
      have hU_le : (n + 2) * (8 * n + 60) + 8 * n ≤ 24 * (n + 2) ^ 2 + 60 := by nlinarith
      let R := (H + 1) * (12 * (H + B + n + 4) + 70)
      have h1 : ((n + 2) * (8 * n + 60) + 12) + (R + 7 * B + 8 * n + H + 132) + 1 =
          R + (7 * B + ((n + 2) * (8 * n + 60) + 8 * n) + H + 145) := by ring
      have h2 : Fst = R + (20 * B + 40 * (n + 2) ^ 2 + 250) := by dsimp only [Fst, R]; ring
      rw [h1, h2]; exact Nat.add_le_add_left (by omega) R)
    exact ⟨_, (evalProg_steps_le_fuel hres).2,
      by simpa [detManyOneStepProg, detManyOneStepFn, evalBinOp, y, cO, eb, sw, B', h] using hres⟩
  rcases pow2_mul_add_le_exp 2000 40000 40000 with ⟨eb, heb⟩
  refine ⟨runHistProg detManyOneStepProg, eb,
    runHistProg_oracleFree detManyOneStepProg_oracleFree, fun x => ?_⟩
  let n := x.length
  let H := (n + 1) * (4 * n + 8)
  let B := 2 ^ n
  let Fst := (H + 1) * (12 * (H + B + n + 4) + 70) + 20 * B + 40 * (n + 2) ^ 2 + 250
  rcases evalProg_runHist detManyOneStepProg detManyOneStepFn x n Fst
    (fun e hle => by simpa [detManyOneStepFn, stageWord] using hle) (hFstep n) with ⟨s, _, hrun⟩
  have hdom : (n + 1) * (Fst + 60 * B + 30 * (n + 2) * (n + 2) + 20 * H + 30 * n + 800) +
      (H + 1) * (12 * (H + n) + 70) + 12 * H + 12 * n + 300 ≤ eb.eval n := by
    have h1 := heb n
    have hH : H ≤ 8 * (n + 2) ^ 2 := by dsimp only [H]; nlinarith
    have hH1 : H + 1 ≤ 9 * (n + 2) ^ 2 := by nlinarith
    have hp1 : n + 2 ≤ (n + 2) ^ 5 := by
      calc n + 2 = (n + 2) ^ 1 := by simp
        _ ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have hp2 : (n + 2) ^ 2 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have hp3 : (n + 2) ^ 3 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have hp4 : (n + 2) ^ 4 ≤ (n + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
    have hB_part : (n + 1) * ((H + 1) * 12 * B + 80 * B) ≤ 2000 * (n + 2) ^ 5 * B := by
      have ha : (H + 1) * 12 + 80 ≤ 200 * (n + 2) ^ 2 := by nlinarith
      have hb : (n + 1) * ((H + 1) * 12 + 80) ≤ (n + 2) * (200 * (n + 2) ^ 2) :=
        Nat.mul_le_mul (by omega) ha
      have hc : (n + 2) * (200 * (n + 2) ^ 2) = 200 * (n + 2) ^ 3 := by ring
      have hd : (n + 1) * ((H + 1) * 12 + 80) ≤ 2000 * (n + 2) ^ 5 := by nlinarith
      have he : (n + 1) * ((H + 1) * 12 * B + 80 * B) =
          (n + 1) * ((H + 1) * 12 + 80) * B := by ring
      rw [he]; exact Nat.mul_le_mul_right B hd
    have hP_part : (n + 1) * ((H + 1) * (12 * (H + n + 4) + 70) + 70 * (n + 2) ^ 2 +
        20 * H + 30 * n + 1050) + (H + 1) * (12 * (H + n) + 70) + 12 * H + 12 * n + 300 ≤
        40000 * (n + 2) ^ 5 := by
      have hsec : 12 * (H + n + 4) + 70 ≤ 220 * (n + 2) ^ 2 := by nlinarith
      have hmul := Nat.mul_le_mul hH1 hsec
      have heq : 9 * (n + 2) ^ 2 * (220 * (n + 2) ^ 2) = 1980 * (n + 2) ^ 4 := by ring
      have h1in : (H + 1) * (12 * (H + n + 4) + 70) + 70 * (n + 2) ^ 2 + 20 * H + 30 * n + 1050 ≤
          4000 * (n + 2) ^ 4 := by
        have hp24 : (n + 2) ^ 2 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        have hp14 : n + 2 ≤ (n + 2) ^ 4 := by
          calc n + 2 = (n + 2) ^ 1 := by simp
            _ ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
        nlinarith
      have h1out := Nat.mul_le_mul (show n + 1 ≤ n + 2 by omega) h1in
      have heq2 : (n + 2) * (4000 * (n + 2) ^ 4) = 4000 * (n + 2) ^ 5 := by ring
      have htail : (H + 1) * (12 * (H + n) + 70) ≤ (H + 1) * (12 * (H + n + 4) + 70) :=
        Nat.mul_le_mul_left _ (by omega)
      nlinarith
    have hsplit : (n + 1) * (Fst + 60 * B + 30 * (n + 2) * (n + 2) + 20 * H + 30 * n + 800) =
        (n + 1) * ((H + 1) * 12 * B + 80 * B) +
        (n + 1) * ((H + 1) * (12 * (H + n + 4) + 70) + 70 * (n + 2) ^ 2 +
          20 * H + 30 * n + 1050) := by
      dsimp only [Fst]; ring
    rw [hsplit]
    dsimp only [B] at hB_part ⊢
    omega
  exact ⟨[bDetDiag x], s, evalProg_mono hdom hrun, by cases bDetDiag x <;> rfl⟩

/-- Unconditional deterministic separation inside single-exponential time `E = DTIME(2^{O(n)})`:
`bDetDiag ∈ InE` is infinite and co-infinite, satisfies `bDetDiag^c ≤_{1-tt}^p bDetDiag`, and
fails `bDetDiag^c ≤_m^p bDetDiag`. -/
theorem long82_E_det_manyOne_strict_lt_1tt :
    InE bDetDiag ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ bDetDiag w = true) ∧
    (∀ n : Nat, ∃ w : Word, w.length ≥ n ∧ bDetDiag w = false) ∧
    PolyBttRed 1 (compLang bDetDiag) bDetDiag ∧
    ¬ PolyManyOneRed (compLang bDetDiag) bDetDiag := by
  refine ⟨bDetDiag_inE, bDetDiag_nontrivial.1, bDetDiag_nontrivial.2, polyBtt1_comp bDetDiag, ?_⟩
  rintro ⟨f, ⟨pO, pbO, hofO, hcompO⟩, hred⟩
  rcases polyBound_eventually_le_pow2 pbO with ⟨n0, hn0⟩
  rcases exists_index_pair (encodeProg pO) 0 n0 with ⟨e, he_ge, he1, _⟩
  let N := stageLen e
  let s := stageWord e
  have hN_ge : n0 ≤ N := le_trans he_ge (by have := add_le_stageLen e; omega)
  have hpbO_le : pbO.eval N ≤ 2 ^ N := hn0 N hN_ge
  have hs_len : s.length = N := by simp [s, N, stageWord]
  rcases hcompO s with ⟨sO, heO⟩
  have hdec_pO : decodeProg (bitsToNat (unzipBits (natToBits e)).1) = pO := by
    rw [he1, decodeProg_encodeProg]
  have heO' : evalProg (2 ^ N) (decodeProg (bitsToNat (unzipBits (natToBits e)).1)) emptyOracle
      [s] = some (f s, sO) := by
    rw [hdec_pO]; exact evalProg_mono (by simpa [hs_len] using hpbO_le) heO
  let y := f s
  have hy_lt : y.length < stageLen (e + 1) := by
    have h1 := evalProg_length_le heO'
    have h2 := (evalProg_steps_le_fuel heO').2
    simp only [maxEnv, Nat.max_zero, hs_len] at h1
    have hst : stageLen (e + 1) = 4 * 2 ^ N := by
      simp only [stageLen, N]; rw [Nat.pow_add]; ring
    have hN_lt : N < 2 ^ N := Nat.lt_two_pow_self
    dsimp only [y]; omega
  have hlen_fn : ∀ e', stageLen e' ≤
      (detManyOneStepFn (natToBits e') (stageWord e') (2 ^ stageLen e')
        (genHist detManyOneStepFn e')).1.length := by
    intro e'; simp [detManyOneStepFn, stageWord]
  have hinj_fn : ∀ e₁ e₂, e₁ ≠ e₂ →
      (detManyOneStepFn (natToBits e₁) (stageWord e₁) (2 ^ stageLen e₁)
        (genHist detManyOneStepFn e₁)).1 ≠
      (detManyOneStepFn (natToBits e₂) (stageWord e₂) (2 ^ stageLen e₂)
        (genHist detManyOneStepFn e₂)).1 :=
    fun e₁ e₂ hne h => hne (stageWord_inj h)
  have hb_s : bDetDiag s = evalHist (genHist detManyOneStepFn e) y := by
    have hk := genLang_key_eq detManyOneStepFn hlen_fn hinj_fn e
    simpa [bDetDiag, detManyOneStepFn, heO', s, N, y] using hk
  have hred_s : compLang bDetDiag s = bDetDiag y := hred s
  by_cases hys : y = s
  · rw [hys] at hred_s; simp [compLang] at hred_s
  · have hb_y : evalHist (genHist detManyOneStepFn e) y = bDetDiag y := by
      have hagree := evalHist_genHist_eq_genLang detManyOneStepFn hlen_fn hinj_fn
        (m := e + 1) hy_lt
      simp only [genHist, evalHist, lookupStageHist, detManyOneStepFn] at hagree
      have hne_s : (s == y) = false :=
        Bool.eq_false_iff.mpr fun h => hys (beq_iff_eq.mp h).symm
      simp only [s] at hne_s
      rw [hne_s] at hagree
      simpa [bDetDiag, evalHist] using hagree
    rw [hb_y] at hb_s
    simp only [compLang] at hred_s
    rw [hb_s] at hred_s
    cases bDetDiag y <;> simp at hred_s

/-- Conditional `InE` strong nondeterministic separation under `P = NP`: combining
`long82_E_det_manyOne_strict_lt_1tt` with `long82_p_eq_np_collapses_sn_manyOne` gives a nontrivial
`bDetDiag ∈ InE` with `bDetDiag^c ≤_{1-tt}^p bDetDiag` and `¬ (bDetDiag^c ≤_m^{SN} bDetDiag)`. -/
theorem long82_E_sn_sep_under_p_eq_np (hPN : ∀ L, InNP L → InP L) :
    InE bDetDiag ∧
    PolyBttRed 1 (compLang bDetDiag) bDetDiag ∧
    ¬ SNManyOneRed (compLang bDetDiag) bDetDiag := by
  have h := long82_E_det_manyOne_strict_lt_1tt
  refine ⟨h.1, h.2.2.2.1, fun hsn => h.2.2.2.2 ?_⟩
  exact (long82_p_eq_np_collapses_sn_manyOne hPN (compLang bDetDiag) bDetDiag).mp hsn


end PNP.Long82ExpSeparationCore
