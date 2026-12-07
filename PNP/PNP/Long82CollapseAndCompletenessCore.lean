/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Long82SNReducibilityCore

/-!
# Strong Nondeterministic Transitivity, Downward Closures, Collapse Criteria, and High-1 Completeness (Long 1982)

This module completes the unconditional transitivity and inclusion-lattice theorems for Timothy J.
Long's strong nondeterministic polynomial-time reducibilities (`<=_m^{SN}`, `<=_{tt}^{SN}`, and
`<=_T^{SN}`; *Theor. Comput. Sci.* 21(1):1-25, 1982) and proves the core structural collapse
equivalences and completeness characterizations:

1. **Certified Oracle-Table Substitution & Unconditional Transitivity (`long82_sn_transitivity_and_lattice`):**
   Every `NP^B` computation with `B in NP^C inter co-NP^C` is simulated in `NP^C` by guessing a
   certified query-answer table verified under `C` and substituting table lookups for oracle calls.
   This yields unconditional reflexivity and transitivity of `<=_T^{SN}` and `<=_{tt}^{SN}` alongside
   `<=_m^{SN}` and the full inclusion lattice.
2. **Downward Closures (`long82_downward_closures`):**
   - `NP inter co-NP` is closed downward under `<=_T^{SN}`,
   - `NP` and `co-NP` are each closed downward under `<=_m^{SN}`,
   - `<=_{tt}^{SN}` and `<=_T^{SN}` are closed under complement on both sides.
3. **Collapse Equivalences & High-1 Completeness (`long82_collapse_equivalences`, `long82_sn_complete_iff_high1`):**
   - Downward closure of `NP` under `<=_T^{SN}` (or `<=_{1-tt}^p`) is equivalent to `NP = co-NP`,
   - Coincidence of `<=_T^{SN}` with `NP`-oracle reducibility is equivalent to `NP = co-NP`,
   - `P = NP` collapses `<=_m^{SN}` to `<=_m^p` via deterministic polynomial-time prefix search,
   - `<=_T^{SN}`-hardness for `NP` is equivalent to `<=_T^{SN}`-reduction of a concrete universal
     `NP`-complete language `univNP`, to `NP subset NP^A inter co-NP^A`, and to `Sigma_2^P subset NP^A`.
-/

namespace PNP.Long82CollapseAndCompletenessCore

open PNP.Long82SNReducibilityCore

/-! ## Section 1: Certified Oracle-Table Substitution & Unconditional Transitivity -/

/-- Encode a certified oracle query-answer table `(q, b, cert)` as a word list. -/
def encCertTable (tbl : List (Word × Bool × Word)) : Word :=
  encodeWordList (tbl.map fun e => pairWord (pairWord e.1 [e.2.1]) e.2.2)

/-- First matching oracle answer for `q` in a certified table. -/
def certTableLookup (q : Word) : List (Word × Bool × Word) → Option Bool
  | [] => none
  | (q', b, _) :: rest => if q' == q then some b else certTableLookup q rest

/-- Oracle-free program looking up query `fst (var 0)` in certified table `snd (var 0)`,
returning `[true, b]` on hit or `[]` on miss. -/
def lookupTableProg : OracleProg :=
  .sndE (.loopBits (.sndE (.var 0)) (.pairE (.sndE (.var 0)) (.const []))
    (.ite (.sndE (.var 1)) (.var 1)
      (.letE (.fstE (.var 1))
        (.ite (isPairProg (.var 0))
          (.ite (.eqWord (.fstE (.fstE (.fstE (.var 0)))) (.fstE (.var 3)))
            (.pairE (.sndE (.var 0))
              (.unary (.consBit true) (.sndE (.fstE (.fstE (.var 0))))))
            (.pairE (.sndE (.var 0)) (.const [])))
          (.var 2)))))

/-- `lookupTableProg` is `OracleFree`. -/
theorem lookupTableProg_oracleFree : OracleFree lookupTableProg := by
  simp [lookupTableProg, isPairProg, OracleFree]

private theorem evalLoop_lookupTable (xs q t : Word) (B : Oracle) (env : List Word)
    (rem : List (Word × Bool × Word)) (found : Word)
    (hrem : (encCertTable rem).length ≤ t.length)
    (hfnd : found = [] ∨ ∃ b, found = [true, b])
    (hlen : found = [] → rem.length ≤ xs.length) :
    ∃ rem' s, s ≤ xs.length * (10 * t.length + 2 * q.length + 50) ∧
      evalLoop (xs.length * (10 * t.length + 2 * q.length + 50)) xs
        (pairWord (encCertTable rem) found)
        (.ite (.sndE (.var 1)) (.var 1)
          (.letE (.fstE (.var 1))
            (.ite (isPairProg (.var 0))
              (.ite (.eqWord (.fstE (.fstE (.fstE (.var 0)))) (.fstE (.var 3)))
                (.pairE (.sndE (.var 0))
                  (.unary (.consBit true) (.sndE (.fstE (.fstE (.var 0))))))
                (.pairE (.sndE (.var 0)) (.const [])))
              (.var 2))))
        B (pairWord q t :: env) =
      some (pairWord rem'
        (if found = [] then
          match certTableLookup q rem with | none => [] | some b => [true, b]
        else found), s) := by
  induction xs generalizing rem found with
  | nil =>
      rcases hfnd with rfl | ⟨b, rfl⟩
      · have hr0 : rem = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hlen rfl))
        subst hr0; exact ⟨[], 0, by simp, by simp [evalLoop, certTableLookup, encCertTable]⟩
      · exact ⟨encCertTable rem, 0, by simp, by simp [evalLoop]⟩
  | cons bit bs ih =>
      let env1 := [bit] :: pairWord (encCertTable rem) found :: pairWord q t :: env
      have hsnd : evalProg 2 (.sndE (.var 1)) B env1 = some (found, 2) := by
        simpa [env1, evalUnaryOp] using
          evalProg_unary_of (op := .sndW) (f := 2) (evalProg_var_of (f := 1) (by omega) 1 B env1) (by omega)
      rcases hfnd with rfl | ⟨fb, rfl⟩
      · cases rem with
        | nil =>
            have hfst : evalProg 2 (.fstE (.var 1)) B env1 = some ([], 2) := by
              simpa [env1, encCertTable, evalUnaryOp] using
                evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f := 1) (by omega) 1 B env1) (by omega)
            have hisp : evalProg 16 (isPairProg (.var 0)) B ([] :: env1) =
                some ([pairWord (fstWord []) (sndWord []) == []],
                  1 + 1 + (1 + 1) + binOpCost .pairW (fstWord []) (sndWord []) + 1 + 1 +
                    binOpCost .eqWord (pairWord (fstWord []) (sndWord [])) [] + 1) := by
              simpa [isPairProg, evalUnaryOp, evalBinOp] using
                evalProg_binary_of (op := .eqWord) (f := 16)
                  (evalProg_binary_of (op := .pairW) (f := 10)
                    (evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                      1) (by omega) 0 B ([] :: env1)) (by omega))
                    (evalProg_unary_of (op := .sndW) (f := 2) (evalProg_var_of (f :=
                      1) (by omega) 0 B ([] :: env1)) (by omega))
                    (by simp [binOpCost, evalUnaryOp, fstWord, sndWord, unpairWord, parseUnary]))
                  (evalProg_var_of (f := 1) (by omega) 0 B ([] :: env1)) (by simp [binOpCost])
            have hbf : (pairWord (fstWord []) (sndWord []) == []) = false := by decide
            have hite2 := evalProg_ite_of (f := 20)
              (t := .ite (.eqWord (.fstE (.fstE (.fstE (.var 0)))) (.fstE (.var 3)))
                (.pairE (.sndE (.var 0)) (.unary (.consBit true) (.sndE (.fstE (.fstE (.var 0))))))
                (.pairE (.sndE (.var 0)) (.const [])))
              hisp (by simpa [wordToBool, hbf] using evalProg_var_of (f := 1) (by omega) 2 B ([] :: env1)) (by omega)
            have hlet := evalProg_letE_of (f := 24) hfst hite2 (by omega)
            have hstep := evalProg_ite_of (f := 28) (t := .var 1) hsnd (by simpa [wordToBool] using hlet) (by omega)
            rcases ih [] [] (by simp [encCertTable]) (Or.inl rfl) (by simp) with ⟨rem', s₂, _, he₂⟩
            have hres := evalLoop_cons_of (f := (bs.length + 1) * (10 * t.length + 2 * q.length + 50))
              hstep he₂ (by nlinarith)
            exact ⟨rem', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
              by simpa [List.length_cons, certTableLookup, env1] using hres⟩
        | cons hd rest =>
            rcases hd with ⟨q', b', c'⟩
            let wrem := encCertTable ((q', b', c') :: rest)
            let whd := pairWord (pairWord q' [b']) c'
            let wtl := encCertTable rest
            have hwrem : wrem = pairWord whd wtl := rfl
            have hlen_rem : wrem.length ≤ t.length := hrem
            have hlen_hd : whd.length < wrem.length := by simp only [hwrem, pairWord_length]; omega
            have hlen_tl : wtl.length ≤ t.length := by
              have : wrem.length = 2 * whd.length + 1 + wtl.length := by
                rw [hwrem]; simp [pairWord_length]; omega
              omega
            have hlen_q' : q'.length ≤ t.length := by
              have : q'.length < whd.length := by simp only [whd, pairWord_length]; omega
              omega
            have hfst : evalProg 2 (.fstE (.var 1)) B env1 = some (wrem, 2) := by
              simpa [env1, wrem, evalUnaryOp] using
                evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f := 1) (by omega) 1 B env1) (by omega)
            have hfl := fstWord_length_le wrem; have hsl := sndWord_length_le wrem
            have hisp : evalProg (3 * t.length + 12) (isPairProg (.var 0)) B (wrem :: env1) =
                some ([pairWord (fstWord wrem) (sndWord wrem) == wrem],
                  1 + 1 + (1 + 1) + binOpCost .pairW (fstWord wrem) (sndWord wrem) + 1 + 1 +
                    binOpCost .eqWord (pairWord (fstWord wrem) (sndWord wrem)) wrem + 1) := by
              simpa [isPairProg, evalUnaryOp, evalBinOp] using
                evalProg_binary_of (op := .eqWord) (f := 3 * t.length + 12)
                  (evalProg_binary_of (op := .pairW) (f := 3 * t.length + 6)
                    (evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                      1) (by omega) 0 B (wrem :: env1)) (by omega))
                    (evalProg_unary_of (op := .sndW) (f := 2) (evalProg_var_of (f :=
                      1) (by omega) 0 B (wrem :: env1)) (by omega))
                    (by simp [binOpCost, evalUnaryOp]; omega))
                  (evalProg_var_of (f := 1) (by omega) 0 B (wrem :: env1)) (by simp [binOpCost])
            have hbt : (pairWord (fstWord wrem) (sndWord wrem) == wrem) = true := by
              rw [hwrem]; simp
            have hq'e : evalProg 4 (.fstE (.fstE (.fstE (.var 0)))) B (wrem :: env1) = some (q', 4) := by
              have h1 := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                1) (by omega) 0 B (wrem :: env1)) (by omega)
              have h2 := evalProg_unary_of (op := .fstW) (f := 3) h1 (by omega)
              simpa [evalUnaryOp, hwrem, whd] using evalProg_unary_of (op := .fstW) (f := 4) h2 (by omega)
            have hqe : evalProg 2 (.fstE (.var 3)) B (wrem :: env1) = some (q, 2) := by
              simpa [env1, evalUnaryOp] using
                evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                  1) (by omega) 3 B (wrem :: env1)) (by omega)
            have heq := evalProg_binary_of (op := .eqWord) (f := t.length + q.length + 10) hq'e hqe
              (by simp [binOpCost])
            have htle : evalProg 2 (.sndE (.var 0)) B (wrem :: env1) = some (wtl, 2) := by
              simpa [evalUnaryOp, hwrem] using
                evalProg_unary_of (op := .sndW) (f := 2) (evalProg_var_of (f :=
                  1) (by omega) 0 B (wrem :: env1)) (by omega)
            cases hcmp : (q' == q) with
            | true =>
                have hbe : evalProg 5 (.unary (.consBit true) (.sndE (.fstE (.fstE (.var 0))))) B (wrem :: env1) =
                    some ([true, b'], 5) := by
                  have h1 := evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f :=
                    1) (by omega) 0 B (wrem :: env1)) (by omega)
                  have h2 := evalProg_unary_of (op := .fstW) (f := 3) h1 (by omega)
                  have h3 := evalProg_unary_of (op := .sndW) (f := 4) h2 (by omega)
                  simpa [evalUnaryOp, hwrem, whd] using evalProg_unary_of (op := .consBit true) (f := 5) h3 (by omega)
                have hpr := evalProg_binary_of (op := .pairW) (f := 2 * t.length + 14) htle hbe
                  (by simp [binOpCost]; omega)
                have hite3 := evalProg_ite_of (f := 4 * t.length + q.length + 26)
                  (f' := .pairE (.sndE (.var 0)) (.const [])) heq
                  (by simpa [evalBinOp, wordToBool, hcmp] using hpr) (by omega)
                have hite2 := evalProg_ite_of (f := 8 * t.length + q.length + 40) (f' := .var 2) hisp
                  (by simpa [wordToBool, hbt] using hite3) (by omega)
                have hlet := evalProg_letE_of (f := 8 * t.length + q.length + 44) hfst hite2 (by omega)
                have hstep := evalProg_ite_of (f := 8 * t.length + q.length + 48) (t := .var 1) hsnd
                  (by simpa [wordToBool] using hlet) (by omega)
                rcases ih rest [true, b'] hlen_tl (Or.inr ⟨b', rfl⟩) (by intro h; cases h) with ⟨rem', s₂, _, he₂⟩
                have hres := evalLoop_cons_of (f := (bs.length + 1) * (10 * t.length + 2 * q.length + 50))
                  (by simpa [evalBinOp, wtl] using hstep) he₂ (by nlinarith)
                exact ⟨rem', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                  by simpa [List.length_cons, certTableLookup, hcmp, env1, wrem] using hres⟩
            | false =>
                have hnil := evalProg_const_of (w := []) (f := 1) (by simp) B (wrem :: env1)
                have hpr := evalProg_binary_of (op := .pairW) (f := 2 * t.length + 10) htle hnil
                  (by simp [binOpCost]; omega)
                have hite3 := evalProg_ite_of (f := 4 * t.length + q.length + 22)
                  (t := .pairE (.sndE (.var 0)) (.unary (.consBit true) (.sndE (.fstE (.fstE (.var 0)))))) heq
                  (by simpa [evalBinOp, wordToBool, hcmp] using hpr) (by omega)
                have hite2 := evalProg_ite_of (f := 8 * t.length + q.length + 36) (f' := .var 2) hisp
                  (by simpa [wordToBool, hbt] using hite3) (by omega)
                have hlet := evalProg_letE_of (f := 8 * t.length + q.length + 40) hfst hite2 (by omega)
                have hstep := evalProg_ite_of (f := 8 * t.length + q.length + 44) (t := .var 1) hsnd
                  (by simpa [wordToBool] using hlet) (by omega)
                have hlen_r : rest.length ≤ bs.length := by have := hlen rfl; simp at this; omega
                rcases ih rest [] hlen_tl (Or.inl rfl) (fun _ => hlen_r) with ⟨rem', s₂, _, he₂⟩
                have hres := evalLoop_cons_of (f := (bs.length + 1) * (10 * t.length + 2 * q.length + 50))
                  (by simpa [evalBinOp, wtl] using hstep) he₂ (by nlinarith)
                exact ⟨rem', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                  by simpa [List.length_cons, certTableLookup, hcmp, env1, wrem] using hres⟩
      · have hstep := evalProg_ite_of (f := 6)
          (f' := .letE (.fstE (.var 1)) (.ite (isPairProg (.var 0))
            (.ite (.eqWord (.fstE (.fstE (.fstE (.var 0)))) (.fstE (.var 3)))
              (.pairE (.sndE (.var 0)) (.unary (.consBit true) (.sndE (.fstE (.fstE (.var 0))))))
              (.pairE (.sndE (.var 0)) (.const []))) (.var 2)))
          hsnd (by simpa [wordToBool, env1] using evalProg_var_of (f := 1) (by omega) 1 B env1) (by omega)
        rcases ih rem [true, fb] hrem (Or.inr ⟨fb, rfl⟩) (by intro h; cases h) with ⟨rem', s₂, _, he₂⟩
        have hres := evalLoop_cons_of (f := (bs.length + 1) * (10 * t.length + 2 * q.length + 50))
          hstep he₂ (by nlinarith)
        exact ⟨rem', _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
          by simpa [List.length_cons, env1] using hres⟩

/-- Exact evaluation and quadratic step bound for `lookupTableProg` on `pairWord q (encCertTable tbl)`. -/
theorem evalProg_lookupTable (q : Word) (tbl : List (Word × Bool × Word)) (B : Oracle)
    (env : List Word) :
    ∃ s, s ≤ ((encCertTable tbl).length + 1) * (10 * (encCertTable tbl).length + 2 * q.length + 60) ∧
      evalProg (((encCertTable tbl).length + 1) * (10 * (encCertTable tbl).length + 2 * q.length + 60))
        lookupTableProg B (pairWord q (encCertTable tbl) :: env) =
      some (match certTableLookup q tbl with | none => [] | some b => [true, b], s) := by
  let t := encCertTable tbl
  have htlen : tbl.length ≤ t.length := by
    have := list_length_le_encodeWordList (tbl.map fun e => pairWord (pairWord e.1 [e.2.1]) e.2.2)
    simpa [t, encCertTable] using this
  have hsnd : evalProg 2 (.sndE (.var 0)) B (pairWord q t :: env) = some (t, 2) := by
    simpa [evalUnaryOp] using
      evalProg_unary_of (op := .sndW) (f := 2) (evalProg_var_of (f :=
        1) (by omega) 0 B (pairWord q t :: env)) (by omega)
  have hinit := evalProg_binary_of (op := .pairW) (f := 2 * t.length + 8) hsnd
    (evalProg_const_of (w := []) (f := 1) (by simp) B (pairWord q t :: env)) (by simp [binOpCost]; omega)
  rcases evalLoop_lookupTable t q t B env tbl [] (le_refl _) (Or.inl rfl) (fun _ => htlen) with ⟨rem', sL, _, hL⟩
  have hlb := evalProg_loopBits_of (f := (t.length + 1) * (10 * t.length + 2 * q.length + 58))
    hsnd (by simpa [evalBinOp] using hinit) hL (by nlinarith)
  have hres := evalProg_unary_of (op := .sndW)
    (f := (t.length + 1) * (10 * t.length + 2 * q.length + 60)) hlb (by nlinarith)
  exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [lookupTableProg, evalUnaryOp, t] using hres⟩

/-- Rewrite `p` so every `.oracleQuery q` looks up `q` in the certified table at environment index
`depth`, returning `true :: v` on success or `[]` on a table miss. -/
def substOracleTable (depth : Nat) : OracleProg → OracleProg
  | .var idx => .unary (.consBit true) (.var (if idx < depth then idx else idx + 1))
  | .const w => .unary (.consBit true) (.const w)
  | .unary op e =>
      .letE (substOracleTable depth e)
        (.ite (.var 0) (.unary (.consBit true) (.unary op (.unary .tailW (.var 0)))) (.const []))
  | .binary op e₁ e₂ =>
      .letE (substOracleTable depth e₁)
        (.ite (.var 0)
          (.letE (shiftVarsN 1 0 (substOracleTable depth e₂))
            (.ite (.var 0)
              (.unary (.consBit true) (.binary op (.unary .tailW (.var 1)) (.unary .tailW (.var 0))))
              (.const [])))
          (.const []))
  | .ite c t f =>
      .letE (substOracleTable depth c)
        (.ite (.var 0)
          (.ite (.unary .tailW (.var 0))
            (shiftVarsN 1 0 (substOracleTable depth t))
            (shiftVarsN 1 0 (substOracleTable depth f)))
          (.const []))
  | .letE e body =>
      .letE (substOracleTable depth e)
        (.ite (.var 0)
          (.letE (.unary .tailW (.var 0))
            (shiftVarsN 1 1 (substOracleTable (depth + 1) body)))
          (.const []))
  | .loopBits xs init step =>
      .letE (substOracleTable depth xs)
        (.ite (.var 0)
          (.letE (shiftVarsN 1 0 (substOracleTable depth init))
            (.ite (.var 0)
              (.loopBits (.unary .tailW (.var 1)) (.var 0)
                (.ite (.var 1)
                  (.letE (.unary .tailW (.var 1))
                    (.letE (.var 1)
                      (shiftVarsN 4 2 (substOracleTable (depth + 2) step))))
                  (.const [])))
              (.const [])))
          (.const []))
  | .oracleQuery q =>
      .letE (substOracleTable depth q)
        (.ite (.var 0)
          (.letE (.pairE (.unary .tailW (.var 0)) (.var (depth + 1)))
            (clampVars 1 lookupTableProg))
          (.const []))
  | .simProg c a b =>
      .letE (substOracleTable depth c)
        (.ite (.var 0)
          (.letE (shiftVarsN 1 0 (substOracleTable depth a))
            (.ite (.var 0)
              (.letE (shiftVarsN 2 0 (substOracleTable depth b))
                (.ite (.var 0)
                  (.unary (.consBit true)
                    (.simProg (.unary .tailW (.var 2)) (.unary .tailW (.var 1)) (.unary .tailW (.var 0))))
                  (.const [])))
              (.const [])))
          (.const []))

/-- `substOracleTable depth p` is always `OracleFree`. -/
theorem substOracleTable_oracleFree (depth : Nat) (p : OracleProg) :
    OracleFree (substOracleTable depth p) := by
  induction p generalizing depth with
  | var _ | const _ => simp [substOracleTable, OracleFree]
  | unary _ _ ih => exact ⟨ih depth, trivial, trivial, trivial⟩
  | binary _ _ _ ih₁ ih₂ =>
      exact ⟨ih₁ depth, trivial, ⟨shiftVarsN_oracleFree 1 0 _ (ih₂ depth), trivial, ⟨trivial, trivial⟩, trivial⟩,
        trivial⟩
  | ite _ _ _ ihc iht ihf =>
      exact ⟨ihc depth, trivial, ⟨trivial, shiftVarsN_oracleFree 1 0 _ (iht depth),
        shiftVarsN_oracleFree 1 0 _ (ihf depth)⟩, trivial⟩
  | letE _ _ ihe ihb =>
      exact ⟨ihe depth, trivial, ⟨trivial, shiftVarsN_oracleFree 1 1 _ (ihb (depth + 1))⟩, trivial⟩
  | loopBits _ _ _ ihx ihi ihs =>
      exact ⟨ihx depth, trivial, ⟨shiftVarsN_oracleFree 1 0 _ (ihi depth), trivial,
        ⟨trivial, trivial, trivial, ⟨trivial, trivial, shiftVarsN_oracleFree 4 2 _ (ihs (depth + 2))⟩,
          trivial⟩, trivial⟩, trivial⟩
  | oracleQuery _ ihq =>
      exact ⟨ihq depth, trivial, ⟨⟨trivial, trivial⟩, clampVars_oracleFree 1 _ lookupTableProg_oracleFree⟩, trivial⟩
  | simProg _ _ _ ihc iha ihb =>
      exact ⟨ihc depth, trivial, ⟨shiftVarsN_oracleFree 1 0 _ (iha depth), trivial,
        ⟨shiftVarsN_oracleFree 2 0 _ (ihb depth), trivial, ⟨trivial, trivial, trivial⟩, trivial⟩,
        trivial⟩, trivial⟩

private theorem evalProg_bindSome_of {f f₁ f₂ s₁ s₂ : Nat} {e body : OracleProg} {B : Oracle}
    {env : List Word} {ve vr : Word}
    (h₁ : evalProg f₁ e B env = some (true :: ve, s₁))
    (h₂ : evalProg f₂ body B ((true :: ve) :: env) = some (vr, s₂))
    (hf : f₁ + f₂ + 4 ≤ f) :
    evalProg f (.letE e (.ite (.var 0) body (.const []))) B env = some (vr, s₁ + (1 + s₂ + 1) + 1) :=
  evalProg_letE_of h₁
    (evalProg_ite_of (f := f₂ + 2) (f' := .const [])
      (evalProg_var_of (f := 1) (by omega) 0 B ((true :: ve) :: env))
      (by simpa [wordToBool] using h₂) (by omega))
    (by omega)

private theorem evalProg_bindSome_inv {f s : Nat} {e body : OracleProg} {B : Oracle}
    {env : List Word} {v : Word}
    (h : evalProg f (.letE e (.ite (.var 0) body (.const []))) B env = some (true :: v, s)) :
    ∃ f₁ s₁ ve f₂ s₂, f₁ < f ∧ f₂ < f ∧
      evalProg f₁ e B env = some (true :: ve, s₁) ∧
      evalProg f₂ body B ((true :: ve) :: env) = some (true :: v, s₂) := by
  cases f with
  | zero => simp [evalProg] at h
  | succ g =>
      simp only [evalProg] at h; split at h <;> [simp at h; split at h <;> [simp at h; skip]]
      rename_i _ re s₁ h1 _ vr s₂ h2
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      cases hgs : g - s₁ with
      | zero => rw [hgs] at h2; simp [evalProg] at h2
      | succ g' =>
          rw [hgs] at h2; simp only [evalProg] at h2
          cases g' with
          | zero => simp [evalProg] at h2
          | succ g'' =>
              simp only [evalProg, List.getD_cons_zero] at h2
              cases re with
              | nil =>
                  simp only [wordToBool, ↓reduceIte, Bool.false_eq_true] at h2
                  split at h2 <;> [simp at h2; skip]
                  rename_i _ vb _ hb
                  have hvb : vb = [] := (evalProg_det hb (evalProg_const_of (w := []) (f := 1) (by simp) B _)).1
                  subst hvb; simp only [Option.some.injEq, Prod.mk.injEq] at h2; cases h2.1
              | cons b ve =>
                  cases b with
                  | false =>
                      simp only [wordToBool, ↓reduceIte, Bool.false_eq_true] at h2
                      split at h2 <;> [simp at h2; skip]
                      rename_i _ vb _ hb
                      have hvb : vb = [] := (evalProg_det hb (evalProg_const_of (w := []) (f := 1) (by simp) B _)).1
                      subst hvb; simp only [Option.some.injEq, Prod.mk.injEq] at h2; cases h2.1
                  | true =>
                      simp only [wordToBool, ↓reduceIte] at h2
                      split at h2 <;> [simp at h2; skip]
                      rename_i _ vb sb hb
                      simp only [Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
                      exact ⟨g, s₁, ve, g'' + 1 - 1, sb, by omega, by omega, h1, hb⟩

private theorem evalLoop_subst_false (f : Nat) (xs acc : Word) (step : OracleProg) (B : Oracle)
    (env : List Word) (v : Word) (s : Nat) (hacc : wordToBool acc = false)
    (h : evalLoop f xs acc (.ite (.var 1) step (.const [])) B env = some (true :: v, s)) : False := by
  induction xs generalizing f acc s with
  | nil => simp [evalLoop] at h; rcases h with ⟨rfl, _⟩; simp [wordToBool] at hacc
  | cons b bs ih =>
      cases f with
      | zero => simp [evalLoop] at h
      | succ g =>
          simp only [evalLoop] at h; split at h <;> [simp at h; split at h <;> [simp at h; skip]]
          rename_i _ acc' s₁ h1 _ vr s₂ h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
          have hdet := evalProg_ite_of (f := 3) (t := step)
            (evalProg_var_of (f := 1) (by omega) 1 B ([b] :: acc :: env))
            (by simpa [hacc] using evalProg_const_of (w := []) (f := 1) (by simp) B ([b] :: acc :: env)) (by omega)
          have heq : acc' = [] := (evalProg_det h1 hdet).1; subst acc'
          exact ih (g - s₁) [] s₂ rfl h2

/-- Soundness of `substOracleTable`: if `tbl` agrees with `B` on every lookup hit and
`substOracleTable depth p` succeeds with `true :: v`, then `p` evaluates to `v` under `B`. -/
theorem evalProg_substOracleTable_sound
    (B : Oracle) (tbl : List (Word × Bool × Word))
    (htbl : ∀ q b, certTableLookup q tbl = some b → B q = b) :
    ∀ (f depth : Nat) (p : OracleProg) (env₁ env₂ : List Word) (v : Word) (s : Nat),
      env₁.length = depth →
      evalProg f (substOracleTable depth p) emptyOracle (env₁ ++ [encCertTable tbl] ++ env₂) =
        some (true :: v, s) →
      ∃ f' s', evalProg f' p B (env₁ ++ env₂) = some (v, s') := by
  suffices h : ∀ n : Nat, ∀ f, f ≤ n → ∀ depth p env₁ env₂ v s,
      env₁.length = depth →
      evalProg f (substOracleTable depth p) emptyOracle (env₁ ++ [encCertTable tbl] ++ env₂) =
        some (true :: v, s) →
      ∃ f' s', evalProg f' p B (env₁ ++ env₂) = some (v, s') by
    intro f; exact h f f (le_refl _)
  intro n; induction n with
  | zero =>
      intro f hf _ _ _ _ _ _ _ he
      have h0 : f = 0 := by omega
      subst h0; simp [evalProg] at he
  | succ n ih =>
      intro f hf depth p env₁ env₂ v s hlen he
      cases p with
      | var idx =>
          cases f with
          | zero => simp [evalProg] at he
          | succ g =>
              simp only [substOracleTable, evalProg] at he; split at he <;> [simp at he; skip]
              rename_i _ v₁ _ h1
              simp only [evalUnaryOp, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at he
              rcases he with ⟨⟨_, rfl⟩, rfl⟩
              cases g with
              | zero => simp [evalProg] at h1
              | succ _ =>
                  simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
                  refine ⟨1, 1, ?_⟩
                  simp only [evalProg, Option.some.injEq, Prod.mk.injEq, and_true]; split
                  · rename_i hlt
                    simp [List.getD_eq_getElem?_getD, List.append_assoc,
                      List.getElem?_append_left (by omega : idx < env₁.length)]
                  · rename_i hge
                    have h1' : env₁.length ≤ idx := by omega
                    have h2' : (env₁ ++ [encCertTable tbl]).length ≤ idx + 1 := by simp [hlen]; omega
                    have hsub : idx + 1 - (env₁ ++ [encCertTable tbl]).length = idx - env₁.length := by
                      simp [hlen]
                    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                      List.getElem?_append_right h1', List.getElem?_append_right h2', hsub]
      | const w =>
          cases f with
          | zero => simp [evalProg] at he
          | succ g =>
              simp only [substOracleTable, evalProg] at he; split at he <;> [simp at he; skip]
              rename_i _ v₁ _ h1
              simp only [evalUnaryOp, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at he
              rcases he with ⟨⟨_, rfl⟩, rfl⟩
              cases g with
              | zero => simp [evalProg] at h1
              | succ _ =>
                  simp only [evalProg] at h1; split at h1 <;> [skip; simp at h1]
                  simp only [Option.some.injEq, Prod.mk.injEq] at h1; rcases h1 with ⟨rfl, rfl⟩
                  exact ⟨w.length + 1, w.length + 1, evalProg_const_of (le_refl _) B _⟩
      | unary op e =>
          rcases evalProg_bindSome_inv he with ⟨f₁, s₁, ve, f₂, _, hf₁, _, h1, h2⟩
          rcases ih f₁ (by omega) depth e env₁ env₂ ve s₁ hlen h1 with ⟨f₁', t₁, he₁⟩
          have hdet : evalProg 4 (.unary (.consBit true) (.unary op (.unary .tailW (.var 0))))
              emptyOracle ((true :: ve) :: env₁ ++ [encCertTable tbl] ++ env₂) =
              some (true :: evalUnaryOp op ve, 4) := by
            let envU := (true :: ve) :: env₁ ++ [encCertTable tbl] ++ env₂
            have u1 := evalProg_unary_of (op := .tailW) (f := 2) (evalProg_var_of (f :=
              1) (by omega) 0 emptyOracle envU) (by omega)
            have u2 := evalProg_unary_of (op := op) (f := 3) u1 (by omega)
            simpa [envU, evalUnaryOp] using evalProg_unary_of (op := .consBit true) (f := 4) u2 (by omega)
          have heqv := (evalProg_det h2 hdet).1; simp only [List.cons.injEq] at heqv; rcases heqv with ⟨_, rfl⟩
          exact ⟨f₁' + 1, t₁ + 1, evalProg_unary_of he₁ (le_refl _)⟩
      | binary op e₁ e₂ =>
          rcases evalProg_bindSome_inv he with ⟨f₁, s₁, v₁, f₂, _, hf₁, hf₂, h1, h2⟩
          rcases evalProg_bindSome_inv h2 with ⟨f₃, s₃, v₂, f₄, _, hf₃, _, h3, h4⟩
          have hsh := evalProg_shiftVarsN f₃ 1 0 (substOracleTable depth e₂)
            emptyOracle [] [true :: v₁] (env₁ ++ [encCertTable tbl] ++ env₂) rfl rfl
          simp only [List.nil_append, List.singleton_append] at hsh; rw [hsh] at h3
          rcases ih f₁ (by omega) depth e₁ env₁ env₂ v₁ s₁ hlen h1 with ⟨f₁', t₁, he₁⟩
          rcases ih f₃ (by omega) depth e₂ env₁ env₂ v₂ s₃ hlen h3 with ⟨f₂', t₂, he₂⟩
          have hdet : evalProg (binOpCost op v₁ v₂ + 10)
              (.unary (.consBit true) (.binary op (.unary .tailW (.var 1)) (.unary .tailW (.var 0))))
              emptyOracle ((true :: v₂) :: (true :: v₁) :: env₁ ++ [encCertTable tbl] ++ env₂) =
              some (true :: evalBinOp op v₁ v₂, 2 + 2 + binOpCost op v₁ v₂ + 1 + 1) := by
            let envB := (true :: v₂) :: (true :: v₁) :: env₁ ++ [encCertTable tbl] ++ env₂
            have u1 := evalProg_unary_of (op := .tailW) (f := 2) (evalProg_var_of (f :=
              1) (by omega) 1 emptyOracle envB) (by omega)
            have u2 := evalProg_unary_of (op := .tailW) (f := 2) (evalProg_var_of (f :=
              1) (by omega) 0 emptyOracle envB) (by omega)
            have hb := evalProg_binary_of (op := op) (f :=
              binOpCost op v₁ v₂ + 8) u1 u2 (by simp [envB, evalUnaryOp]; omega)
            simpa [envB, evalUnaryOp] using evalProg_unary_of (op := .consBit true) (f :=
              binOpCost op v₁ v₂ + 10) hb (by omega)
          have heqv := (evalProg_det h4 hdet).1; simp only [List.cons.injEq] at heqv; rcases heqv with ⟨_, rfl⟩
          exact ⟨f₁' + f₂' + binOpCost op v₁ v₂ + 1, _, evalProg_binary_of he₁ he₂ (le_refl _)⟩
      | ite c t f' =>
          rcases evalProg_bindSome_inv he with ⟨f₁, s₁, vc, f₂, _, hf₁, hf₂, h1, h2⟩
          rcases ih f₁ (by omega) depth c env₁ env₂ vc s₁ hlen h1 with ⟨f₁', t₁, he₁⟩
          cases f₂ with
          | zero => simp [evalProg] at h2
          | succ g₂ =>
              simp only [evalProg] at h2; split at h2 <;> [simp at h2; split at h2 <;> [simp at h2; skip]]
              rename_i _ vcond sc hc _ vbr sbr hbr
              simp only [Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
              have hcdet : evalProg 2 (.unary .tailW (.var 0)) emptyOracle
                  ((true :: vc) :: env₁ ++ [encCertTable tbl] ++ env₂) = some (vc, 2) := by
                simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 0 emptyOracle
                    ((true :: vc) :: env₁ ++ [encCertTable tbl] ++ env₂)) (by omega)
              have hceq : vcond = vc := (evalProg_det hc hcdet).1; subst vcond
              cases hwb : wordToBool vc with
              | true =>
                  simp only [hwb, ↓reduceIte] at hbr
                  have hsh := evalProg_shiftVarsN (g₂ - sc) 1 0 (substOracleTable depth t)
                    emptyOracle [] [true :: vc] (env₁ ++ [encCertTable tbl] ++ env₂) rfl rfl
                  simp only [List.nil_append, List.singleton_append] at hsh; rw [hsh] at hbr
                  rcases ih (g₂ - sc) (by omega) depth t env₁ env₂ v sbr hlen hbr with ⟨f₂', t₂, he₂⟩
                  exact ⟨f₁' + f₂' + 1, _, evalProg_ite_of he₁ (by simpa [hwb] using he₂) (le_refl _)⟩
              | false =>
                  simp only [hwb, ↓reduceIte, Bool.false_eq_true] at hbr
                  have hsh := evalProg_shiftVarsN (g₂ - sc) 1 0 (substOracleTable depth f')
                    emptyOracle [] [true :: vc] (env₁ ++ [encCertTable tbl] ++ env₂) rfl rfl
                  simp only [List.nil_append, List.singleton_append] at hsh; rw [hsh] at hbr
                  rcases ih (g₂ - sc) (by omega) depth f' env₁ env₂ v sbr hlen hbr with ⟨f₂', t₂, he₂⟩
                  exact ⟨f₁' + f₂' + 1, _, evalProg_ite_of he₁ (by simpa [hwb] using he₂) (le_refl _)⟩
      | letE e body =>
          rcases evalProg_bindSome_inv he with ⟨f₁, s₁, ve, f₂, _, hf₁, hf₂, h1, h2⟩
          rcases ih f₁ (by omega) depth e env₁ env₂ ve s₁ hlen h1 with ⟨f₁', t₁, he₁⟩
          cases f₂ with
          | zero => simp [evalProg] at h2
          | succ g₂ =>
              simp only [evalProg] at h2; split at h2 <;> [simp at h2; split at h2 <;> [simp at h2; skip]]
              rename_i _ vbind sb hb _ vb sbr hbr
              simp only [Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
              have hbdet : evalProg 2 (.unary .tailW (.var 0)) emptyOracle
                  ((true :: ve) :: env₁ ++ [encCertTable tbl] ++ env₂) = some (ve, 2) := by
                simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 0 emptyOracle
                    ((true :: ve) :: env₁ ++ [encCertTable tbl] ++ env₂)) (by omega)
              have hbeq : vbind = ve := (evalProg_det hb hbdet).1; subst vbind
              have hsh := evalProg_shiftVarsN (g₂ - sb) 1 1 (substOracleTable (depth + 1) body)
                emptyOracle [ve] [true :: ve] (env₁ ++ [encCertTable tbl] ++ env₂) rfl rfl
              simp only [List.cons_append, List.nil_append] at hsh; rw [hsh] at hbr
              rcases ih (g₂ - sb) (by omega) (depth + 1) body (ve :: env₁) env₂ v sbr (by simp [hlen]) hbr
                with ⟨f₂', t₂, he₂⟩
              exact ⟨f₁' + f₂' + 1, _, evalProg_letE_of he₁ he₂ (le_refl _)⟩
      | loopBits xs init step =>
          rcases evalProg_bindSome_inv he with ⟨f₁, s₁, vxs, f₂, _, hf₁, hf₂, h1, h2⟩
          rcases evalProg_bindSome_inv h2 with ⟨f₃, s₃, vinit, f₄, _, hf₃, hf₄, h3, h4⟩
          have hsh := evalProg_shiftVarsN f₃ 1 0 (substOracleTable depth init)
            emptyOracle [] [true :: vxs] (env₁ ++ [encCertTable tbl] ++ env₂) rfl rfl
          simp only [List.nil_append, List.singleton_append] at hsh; rw [hsh] at h3
          rcases ih f₁ (by omega) depth xs env₁ env₂ vxs s₁ hlen h1 with ⟨f₁', t₁, he₁⟩
          rcases ih f₃ (by omega) depth init env₁ env₂ vinit s₃ hlen h3 with ⟨f₂', t₂, he₂⟩
          cases f₄ with
          | zero => simp [evalProg] at h4
          | succ g₄ =>
              simp only [evalProg] at h4
              split at h4 <;> [simp at h4; split at h4 <;> [simp at h4; split at h4 <;> [simp at h4; skip]]]
              rename_i _ vxs' sx hx _ vini' si hi _ vr sl hl
              simp only [Option.some.injEq, Prod.mk.injEq] at h4; rcases h4 with ⟨rfl, _⟩
              have hxdet : evalProg 2 (.unary .tailW (.var 1)) emptyOracle
                  ((true :: vinit) :: (true :: vxs) :: env₁ ++ [encCertTable tbl] ++ env₂) = some (vxs, 2) := by
                simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 1 emptyOracle
                    ((true :: vinit) :: (true :: vxs) :: env₁ ++ [encCertTable tbl] ++ env₂)) (by omega)
              have hidet : evalProg 1 (.var 0) emptyOracle
                  ((true :: vinit) :: (true :: vxs) :: env₁ ++ [encCertTable tbl] ++ env₂) =
                    some (true :: vinit, 1) := by
                simp [evalProg]
              have hxeq : vxs' = vxs := (evalProg_det hx hxdet).1; subst vxs'
              have hieq : vini' = true :: vinit := (evalProg_det hi hidet).1; subst vini'
              have hloop : ∀ (fl : Nat) (bs acc : Word) (sl' : Nat), fl ≤ n →
                  evalLoop fl bs (true :: acc)
                    (.ite (.var 1) (.letE (.unary .tailW (.var 1))
                      (.letE (.var 1) (shiftVarsN 4 2 (substOracleTable (depth + 2) step)))) (.const []))
                    emptyOracle ((true :: vinit) :: (true :: vxs) :: env₁ ++ [encCertTable tbl] ++ env₂) =
                    some (true :: v, sl') →
                  ∃ fl' tl', evalLoop fl' bs acc step B (env₁ ++ env₂) = some (v, tl') := by
                intro fl bs; induction bs generalizing fl with
                | nil =>
                    intro acc sl' _ hL; simp [evalLoop] at hL; rcases hL with ⟨rfl, _⟩
                    exact ⟨0, 0, by simp [evalLoop]⟩
                | cons b bs' ihb =>
                    intro acc sl' hfl hL
                    cases fl with
                    | zero => simp [evalLoop] at hL
                    | succ gl =>
                        simp only [evalLoop] at hL
                        split at hL <;> [simp at hL; split at hL <;> [simp at hL; skip]]
                        rename_i _ acc' sstep hst _ vr' srest hrest
                        simp only [Option.some.injEq, Prod.mk.injEq] at hL; rcases hL with ⟨rfl, _⟩
                        cases gl with
                        | zero => simp [evalProg] at hst
                        | succ gl1 =>
                            simp only [evalProg] at hst
                            cases gl1 with
                            | zero => simp [evalProg] at hst
                            | succ gl2 =>
                                simp only [evalProg, List.getD_cons_succ, List.getD_cons_zero, wordToBool,
                                  ↓reduceIte] at hst
                                split at hst <;> [simp at hst; skip]
                                rename_i _ va sa ha
                                simp only [Option.some.injEq, Prod.mk.injEq] at hst; rcases hst with ⟨rfl, _⟩
                                simp only [Nat.add_sub_cancel] at ha
                                cases gl2 with
                                | zero => simp [evalProg] at ha
                                | succ gl3 =>
                                    simp only [evalProg] at ha
                                    split at ha <;> [simp at ha; split at ha <;> [simp at ha; skip]]
                                    rename_i _ va1 sa1 ha1 _ va2 sa2 ha2
                                    simp only [Option.some.injEq, Prod.mk.injEq] at ha; rcases ha with ⟨rfl, _⟩
                                    have hdet1 : evalProg 2 (.unary .tailW (.var 1)) emptyOracle
                                        ([b] :: (true :: acc) :: (true :: vinit) :: (true :: vxs) ::
                                          env₁ ++ [encCertTable tbl] ++ env₂) = some (acc, 2) := by
                                      simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                                        (evalProg_var_of (f := 1) (by omega) 1 emptyOracle
                                          ([b] :: (true :: acc) :: (true :: vinit) :: (true :: vxs) ::
                                            env₁ ++ [encCertTable tbl] ++ env₂)) (by omega)
                                    have heq1 : va1 = acc := (evalProg_det ha1 hdet1).1; subst va1
                                    cases hgl4 : gl3 - sa1 with
                                    | zero => rw [hgl4] at ha2; simp [evalProg] at ha2
                                    | succ gl4 =>
                                        rw [hgl4] at ha2; simp only [evalProg] at ha2
                                        split at ha2 <;> [simp at ha2; split at ha2 <;> [simp at ha2; skip]]
                                        rename_i _ vb1 sb1 hb1 _ vbody sbody hbody
                                        simp only [Option.some.injEq, Prod.mk.injEq] at ha2; rcases ha2 with ⟨rfl, _⟩
                                        have hdet2 : evalProg 1 (.var 1) emptyOracle
                                            (acc :: [b] :: (true :: acc) :: (true :: vinit) :: (true :: vxs) ::
                                              env₁ ++ [encCertTable tbl] ++ env₂) = some ([b], 1) := by
                                          simpa using evalProg_var_of (f := 1) (by omega) 1 emptyOracle
                                            (acc :: [b] :: (true :: acc) :: (true :: vinit) :: (true :: vxs) ::
                                              env₁ ++ [encCertTable tbl] ++ env₂)
                                        have heq2 : vb1 = [b] := (evalProg_det hb1 hdet2).1; subst vb1
                                        have hshs := evalProg_shiftVarsN (gl4 - sb1) 4 2
                                          (substOracleTable (depth + 2) step) emptyOracle [[b], acc]
                                          [[b], true :: acc, true :: vinit, true :: vxs]
                                          (env₁ ++ [encCertTable tbl] ++ env₂) rfl rfl
                                        simp only [List.cons_append, List.nil_append] at hshs
                                        have hbody' : evalProg (gl4 - sb1) (substOracleTable (depth + 2) step)
                                            emptyOracle (([b] :: acc :: env₁) ++ [encCertTable tbl] ++ env₂) =
                                            some (vbody, sbody) := by
                                          simpa [List.cons_append] using hshs.symm.trans hbody
                                        cases vbody with
                                        | nil => exact False.elim (evalLoop_subst_false _ _ _ _ _ _ _ _ rfl hrest)
                                        | cons ab accw =>
                                            cases ab with
                                            | false => exact False.elim (evalLoop_subst_false _ _ _ _ _ _ _ _ rfl hrest)
                                            | true =>
                                                rcases ih (gl4 - sb1) (by omega) (depth + 2) step ([b] :: acc :: env₁)
                                                  env₂ accw sbody (by simp [hlen]) hbody' with ⟨fs', ts', hs'⟩
                                                rcases ihb (gl3 + 3 - sstep) accw srest (by omega) hrest with ⟨fr',
                                                  tr', hr'⟩
                                                exact ⟨fs' + fr' + 1, _, evalLoop_cons_of hs' hr' (le_refl _)⟩
              rcases hloop (g₄ - sx - si) vxs vinit sl (by omega) hl with ⟨fl', tl', hL'⟩
              exact ⟨f₁' + f₂' + fl' + 1, _, evalProg_loopBits_of he₁ he₂ hL' (le_refl _)⟩
      | oracleQuery q =>
          rcases evalProg_bindSome_inv he with ⟨f₁, s₁, vq, f₂, _, hf₁, _, h1, h2⟩
          rcases ih f₁ (by omega) depth q env₁ env₂ vq s₁ hlen h1 with ⟨f₁', t₁, he₁⟩
          cases f₂ with
          | zero => simp [evalProg] at h2
          | succ g₂ =>
              simp only [evalProg] at h2; split at h2 <;> [simp at h2; split at h2 <;> [simp at h2; skip]]
              rename_i _ vpr spr hpr _ vlu slu hlu
              simp only [Option.some.injEq, Prod.mk.injEq] at h2; rcases h2 with ⟨rfl, _⟩
              have hvar : ((true :: vq) :: env₁ ++ [encCertTable tbl] ++ env₂).getD (depth + 1) [] =
                encCertTable tbl := by
                have hlen1 : ((true :: vq) :: env₁).length = depth + 1 := by simp [hlen]
                rw [show (true :: vq) :: env₁ ++ [encCertTable tbl] ++ env₂ =
                    ((true :: vq) :: env₁) ++ (encCertTable tbl :: env₂) by simp [List.append_assoc]]
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1, Nat.sub_self]; rfl
              have hprdet : evalProg (2 * vq.length + (encCertTable tbl).length + 10)
                  (.pairE (.unary .tailW (.var 0)) (.var (depth + 1))) emptyOracle
                  ((true :: vq) :: env₁ ++ [encCertTable tbl] ++ env₂) =
                  some (pairWord vq (encCertTable tbl), 2 + 1 + binOpCost .pairW vq (encCertTable tbl) + 1) := by
                let envQ := (true :: vq) :: env₁ ++ [encCertTable tbl] ++ env₂
                have h1' := evalProg_unary_of (op := .tailW) (f := 2) (evalProg_var_of (f :=
                  1) (by omega) 0 emptyOracle envQ) (by omega)
                have h2' := evalProg_var_of (f := 1) (by omega) (depth + 1) emptyOracle envQ
                rw [show envQ.getD (depth + 1) [] = encCertTable tbl from hvar] at h2'
                simpa [envQ, evalUnaryOp, evalBinOp] using
                  evalProg_binary_of (op := .pairW) (f := 2 * vq.length + (encCertTable tbl).length + 10) h1' h2'
                    (by simp [envQ, binOpCost, evalUnaryOp]; omega)
              have hpeq : vpr = pairWord vq (encCertTable tbl) := (evalProg_det hpr hprdet).1; subst vpr
              rw [evalProg_clamp1_cons] at hlu
              rcases evalProg_lookupTable vq tbl emptyOracle [] with ⟨sl', _, hlu'⟩
              have hleq := (evalProg_det hlu hlu').1
              cases hlk : certTableLookup vq tbl with
              | none => rw [hlk] at hleq; cases hleq
              | some b =>
                  rw [hlk] at hleq; simp only [List.cons.injEq] at hleq; rcases hleq with ⟨_, rfl⟩
                  rw [← htbl vq b hlk]
                  exact ⟨f₁' + 1, t₁ + 1, evalProg_query_of he₁ (le_refl _)⟩
      | simProg c a b =>
          rcases evalProg_bindSome_inv he with ⟨f₁, s₁, vc, f₂, _, hf₁, hf₂, h1, h2⟩
          rcases evalProg_bindSome_inv h2 with ⟨f₃, s₃, va, f₄, _, hf₃, hf₄, h3, h4⟩
          rcases evalProg_bindSome_inv h4 with ⟨f₅, s₅, vb, f₆, _, hf₅, _, h5, h6⟩
          have hsh1 := evalProg_shiftVarsN f₃ 1 0 (substOracleTable depth a)
            emptyOracle [] [true :: vc] (env₁ ++ [encCertTable tbl] ++ env₂) rfl rfl
          simp only [List.nil_append, List.singleton_append] at hsh1; rw [hsh1] at h3
          have hsh2 := evalProg_shiftVarsN f₅ 2 0 (substOracleTable depth b)
            emptyOracle [] [true :: va, true :: vc] (env₁ ++ [encCertTable tbl] ++ env₂) rfl rfl
          simp only [List.nil_append, List.cons_append] at hsh2; rw [hsh2] at h5
          rcases ih f₁ (by omega) depth c env₁ env₂ vc s₁ hlen h1 with ⟨f₁', t₁, he₁⟩
          rcases ih f₃ (by omega) depth a env₁ env₂ va s₃ hlen h3 with ⟨f₂', t₂, he₂⟩
          rcases ih f₅ (by omega) depth b env₁ env₂ vb s₅ hlen h5 with ⟨f₃', t₃, he₃⟩
          let envS := (true :: vb) :: (true :: va) :: (true :: vc) :: env₁ ++ [encCertTable tbl] ++ env₂
          have hc' : evalProg 2 (.unary .tailW (.var 2)) emptyOracle envS = some (vc, 2) := by
            simpa [envS, evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 2 emptyOracle envS) (by omega)
          have ha' : evalProg 2 (.unary .tailW (.var 1)) emptyOracle envS = some (va, 2) := by
            simpa [envS, evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 1 emptyOracle envS) (by omega)
          have hb' : evalProg 2 (.unary .tailW (.var 0)) emptyOracle envS = some (vb, 2) := by
            simpa [envS, evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 0 emptyOracle envS) (by omega)
          have hsimDet := evalProg_simProg_of (f := vb.length + 10) hc' ha' hb' (by omega)
          have hsimB := evalProg_simProg_of (f := f₁' + f₂' + f₃' + vb.length + 1) he₁ he₂ he₃ (le_refl _)
          cases hsub : evalProg vb.length (decodeProg (bitsToNat vc)) emptyOracle [va] with
          | none =>
              rw [hsub] at hsimDet hsimB; dsimp only at hsimDet hsimB
              have hdet := evalProg_unary_of (op := .consBit true) (f := vb.length + 12) hsimDet (by omega)
              have heqv := (evalProg_det h6 hdet).1; simp only [evalUnaryOp, List.cons.injEq] at heqv
              rcases heqv with ⟨_, rfl⟩
              exact ⟨_, _, hsimB⟩
          | some pr =>
              rcases pr with ⟨res, _⟩; rw [hsub] at hsimDet hsimB; dsimp only at hsimDet hsimB
              have hdet := evalProg_unary_of (op := .consBit true) (f := vb.length + 12) hsimDet (by omega)
              have heqv := (evalProg_det h6 hdet).1; simp only [evalUnaryOp, List.cons.injEq] at heqv
              rcases heqv with ⟨_, rfl⟩
              exact ⟨_, _, hsimB⟩

mutual
/-- Collect the finite list of oracle queries issued during `evalProg fuel p B env`. -/
def collectQueries : Nat → OracleProg → Oracle → List Word → List Word
  | 0, _, _, _ => []
  | _ + 1, .var _, _, _ => []
  | _ + 1, .const _, _, _ => []
  | g + 1, .unary _ e, B, env => collectQueries g e B env
  | g + 1, .binary _ e₁ e₂, B, env =>
      match evalProg g e₁ B env with
      | none => collectQueries g e₁ B env
      | some (_, s₁) => collectQueries g e₁ B env ++ collectQueries (g - s₁) e₂ B env
  | g + 1, .ite c t f, B, env =>
      match evalProg g c B env with
      | none => collectQueries g c B env
      | some (vc, s₁) =>
          collectQueries g c B env ++
            collectQueries (g - s₁) (if wordToBool vc then t else f) B env
  | g + 1, .letE e body, B, env =>
      match evalProg g e B env with
      | none => collectQueries g e B env
      | some (ve, s₁) => collectQueries g e B env ++ collectQueries (g - s₁) body B (ve :: env)
  | g + 1, .loopBits xs init step, B, env =>
      match evalProg g xs B env with
      | none => collectQueries g xs B env
      | some (vxs, s₁) =>
          match evalProg (g - s₁) init B env with
          | none => collectQueries g xs B env ++ collectQueries (g - s₁) init B env
          | some (vinit, s₂) =>
              collectQueries g xs B env ++ collectQueries (g - s₁) init B env ++
                collectLoopQueries (g - s₁ - s₂) vxs vinit step B env
  | g + 1, .oracleQuery q, B, env =>
      match evalProg g q B env with
      | none => collectQueries g q B env
      | some (vq, _) => vq :: collectQueries g q B env
  | g + 1, .simProg c a b, B, env =>
      match evalProg g c B env with
      | none => collectQueries g c B env
      | some (_, s₁) =>
          match evalProg (g - s₁) a B env with
          | none => collectQueries g c B env ++ collectQueries (g - s₁) a B env
          | some (_, s₂) =>
              collectQueries g c B env ++ collectQueries (g - s₁) a B env ++
                collectQueries (g - s₁ - s₂) b B env
termination_by fuel _ _ _ => (fuel, 1)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Collect oracle queries issued during `evalLoop fuel xs acc step B env`. -/
def collectLoopQueries : Nat → Word → Word → OracleProg → Oracle → List Word → List Word
  | _, [], _, _, _, _ => []
  | 0, _ :: _, _, _, _, _ => []
  | g + 1, b :: bs, acc, step, B, env =>
      match evalProg g step B ([b] :: acc :: env) with
      | none => collectQueries g step B ([b] :: acc :: env)
      | some (acc', s₁) =>
          collectQueries g step B ([b] :: acc :: env) ++
            collectLoopQueries (g - s₁) bs acc' step B env
termination_by fuel _ _ _ _ _ => (fuel, 0)
decreasing_by
  all_goals simp_wf
  all_goals omega
end

/-- Every execution taking `s` steps makes at most `s` oracle queries, each of length at most
`maxEnv env + s`. -/
theorem collectQueries_bounds :
    ∀ (f : Nat) (p : OracleProg) (B : Oracle) (env : List Word) (v : Word) (s : Nat),
      evalProg f p B env = some (v, s) →
      (collectQueries f p B env).length ≤ s ∧
        ∀ q ∈ collectQueries f p B env, q.length ≤ maxEnv env + s := by
  suffices h : ∀ n : Nat,
      (∀ f, f ≤ n → ∀ p B env v s, evalProg f p B env = some (v, s) →
        (collectQueries f p B env).length ≤ s ∧
          ∀ q ∈ collectQueries f p B env, q.length ≤ maxEnv env + s) ∧
      (∀ f, f ≤ n → ∀ xs acc step B env v s, evalLoop f xs acc step B env = some (v, s) →
        (collectLoopQueries f xs acc step B env).length ≤ s ∧
          ∀ q ∈ collectLoopQueries f xs acc step B env,
            q.length ≤ max (maxEnv env) acc.length + s) by
    intro f; exact (h f).1 f (le_refl _)
  intro n; induction n with
  | zero =>
      refine ⟨fun f hf _ _ _ _ _ he => ?_, fun f hf xs _ _ _ _ _ _ he => ?_⟩
      · have h0 : f = 0 := by omega
        subst h0; simp [evalProg] at he
      · have h0 : f = 0 := by omega
        subst h0; cases xs with
        | nil => simp [collectLoopQueries]
        | cons _ _ => simp [evalLoop] at he
  | succ n ih =>
      have hloop : ∀ f, f ≤ n + 1 → ∀ xs acc step B env v s,
          evalLoop f xs acc step B env = some (v, s) →
          (collectLoopQueries f xs acc step B env).length ≤ s ∧
            ∀ q ∈ collectLoopQueries f xs acc step B env,
              q.length ≤ max (maxEnv env) acc.length + s := by
        intro f hf xs acc step B env v s he
        cases xs with
        | nil => simp [collectLoopQueries]
        | cons b bs =>
            cases f with
            | zero => simp [evalLoop] at he
            | succ g =>
                simp only [evalLoop] at he
                split at he <;> [simp at he; split at he <;> [simp at he; skip]]
                rename_i _ acc' s₁ h1 _ vr s₂ h2
                simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
                have b1 := ih.1 g (by omega) step B ([b] :: acc :: env) acc' s₁ h1
                have b2 := ih.2 (g - s₁) (by omega) bs acc' step B env vr s₂ h2
                have hm1 : maxEnv ([b] :: acc :: env) ≤ max (maxEnv env) acc.length + 1 := by
                  simp only [maxEnv, List.length_singleton]; omega
                have hacc' : acc'.length ≤ max (maxEnv env) acc.length + s₁ + 1 := by
                  have := evalProg_length_le h1; omega
                simp only [collectLoopQueries, h1, List.length_append, List.mem_append]
                refine ⟨by omega, fun q hq => ?_⟩
                rcases hq with hq | hq
                · have := b1.2 q hq; omega
                · have := b2.2 q hq; omega
      refine ⟨fun f hf p B env v s he => ?_, hloop⟩
      cases f with
      | zero => simp [evalProg] at he
      | succ g =>
          cases p with
          | var _ => simp [collectQueries]
          | const _ => simp [collectQueries]
          | unary _ e =>
              simp only [evalProg] at he; split at he <;> [simp at he; skip]
              rename_i _ v₁ s₁ h1
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have b1 := ih.1 g (by omega) e B env v₁ s₁ h1
              exact ⟨by simp [collectQueries]; omega, fun q hq => by
                simp only [collectQueries] at hq; have := b1.2 q hq; omega⟩
          | binary op e₁ e₂ =>
              simp only [evalProg] at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ v₁ s₁ h1 _ v₂ s₂ h2; split at he <;> [skip; simp at he]
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have b1 := ih.1 g (by omega) e₁ B env v₁ s₁ h1
              have b2 := ih.1 (g - s₁) (by omega) e₂ B env v₂ s₂ h2
              simp only [collectQueries, h1, List.length_append, List.mem_append]
              exact ⟨by omega, fun q hq => by
                rcases hq with hq | hq <;> [have := b1.2 q hq; have := b2.2 q hq] <;> omega⟩
          | ite c t f' =>
              simp only [evalProg] at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ vc s₁ h1 _ vr s₂ h2
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have b1 := ih.1 g (by omega) c B env vc s₁ h1
              have b2 := ih.1 (g - s₁) (by omega) _ B env vr s₂ h2
              simp only [collectQueries, h1, List.length_append, List.mem_append]
              exact ⟨by omega, fun q hq => by
                rcases hq with hq | hq <;> [have := b1.2 q hq; have := b2.2 q hq] <;> omega⟩
          | letE e body =>
              simp only [evalProg] at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ ve s₁ h1 _ vr s₂ h2
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have b1 := ih.1 g (by omega) e B env ve s₁ h1
              have b2 := ih.1 (g - s₁) (by omega) body B (ve :: env) vr s₂ h2
              have hve : maxEnv (ve :: env) ≤ maxEnv env + s₁ := by
                have := evalProg_length_le h1; simp only [maxEnv]; omega
              simp only [collectQueries, h1, List.length_append, List.mem_append]
              exact ⟨by omega, fun q hq => by
                rcases hq with hq | hq <;> [have := b1.2 q hq; have := b2.2 q hq] <;> omega⟩
          | loopBits xs init step =>
              simp only [evalProg] at he
              split at he <;> [simp at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]]
              rename_i _ vxs s₁ h1 _ vinit s₂ h2 _ vr s₃ h3
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have b1 := ih.1 g (by omega) xs B env vxs s₁ h1
              have b2 := ih.1 (g - s₁) (by omega) init B env vinit s₂ h2
              have b3 := ih.2 (g - s₁ - s₂) (by omega) vxs vinit step B env vr s₃ h3
              have hvinit : vinit.length ≤ maxEnv env + s₂ := evalProg_length_le h2
              simp only [collectQueries, h1, h2, List.length_append, List.mem_append]
              refine ⟨by omega, fun q hq => ?_⟩
              rcases hq with (hq | hq) | hq
              · have := b1.2 q hq; omega
              · have := b2.2 q hq; omega
              · have := b3.2 q hq; omega
          | oracleQuery q =>
              simp only [evalProg] at he; split at he <;> [simp at he; skip]
              rename_i _ vq s₁ h1
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have b1 := ih.1 g (by omega) q B env vq s₁ h1
              have hvq : vq.length ≤ maxEnv env + s₁ := evalProg_length_le h1
              simp only [collectQueries, h1, List.length_cons, List.mem_cons]
              refine ⟨by omega, fun w hw => ?_⟩
              rcases hw with rfl | hw
              · omega
              · have := b1.2 w hw; omega
          | simProg c a b =>
              simp only [evalProg] at he
              split at he <;> [simp at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]]
              rename_i _ vc s₁ h1 _ va s₂ h2 _ vb s₃ h3; split at he <;> [skip; simp at he]
              have hs_ge : s₁ + s₂ + s₃ + 1 ≤ s := by
                cases h4 : evalProg vb.length (decodeProg (bitsToNat vc)) emptyOracle [va] <;> (
                  simp only [h4, Option.some.injEq, Prod.mk.injEq] at he; omega)
              have b1 := ih.1 g (by omega) c B env vc s₁ h1
              have b2 := ih.1 (g - s₁) (by omega) a B env va s₂ h2
              have b3 := ih.1 (g - s₁ - s₂) (by omega) b B env vb s₃ h3
              simp only [collectQueries, h1, h2, List.length_append, List.mem_append]
              refine ⟨by omega, fun w hw => ?_⟩
              rcases hw with (hw | hw) | hw
              · have := b1.2 w hw; omega
              · have := b2.2 w hw; omega
              · have := b3.2 w hw; omega

/-- Completeness and explicit polynomial step bound for `substOracleTable`: when `tbl` covers every
query in `collectQueries f p B (env₁ ++ env₂)` with the true `B`-answer, `substOracleTable` produces
`true :: v` in at most `s * ((t.length + 2) * (10 * t.length + 2 * Bnd + 80) + 200)` steps. -/
theorem evalProg_substOracleTable_complete
    (B : Oracle) (tbl : List (Word × Bool × Word)) (Bnd : Nat) :
    ∀ (f depth : Nat) (p : OracleProg) (env₁ env₂ : List Word) (v : Word) (s : Nat),
      env₁.length = depth →
      evalProg f p B (env₁ ++ env₂) = some (v, s) →
      maxEnv (env₁ ++ env₂) + s ≤ Bnd →
      (∀ q ∈ collectQueries f p B (env₁ ++ env₂), certTableLookup q tbl = some (B q)) →
      ∃ s', s' ≤ s * (((encCertTable tbl).length + 2) * (10 * (encCertTable tbl).length + 2 * Bnd + 80) + 200) ∧
        evalProg (s * (((encCertTable tbl).length + 2) * (10 * (encCertTable tbl).length + 2 * Bnd + 80) + 200))
          (substOracleTable depth p) emptyOracle (env₁ ++ [encCertTable tbl] ++ env₂) =
          some (true :: v, s') := by
  let t := encCertTable tbl
  let K := (t.length + 2) * (10 * t.length + 2 * Bnd + 80) + 200
  have hK : 200 ≤ K := by dsimp only [K]; omega
  suffices h : ∀ n : Nat,
      (∀ f, f ≤ n → ∀ depth p env₁ env₂ v s,
        env₁.length = depth → evalProg f p B (env₁ ++ env₂) = some (v, s) →
        maxEnv (env₁ ++ env₂) + s ≤ Bnd →
        (∀ q ∈ collectQueries f p B (env₁ ++ env₂), certTableLookup q tbl = some (B q)) →
        ∃ s', s' ≤ s * K ∧
          evalProg (s * K) (substOracleTable depth p) emptyOracle (env₁ ++ [t] ++ env₂) =
            some (true :: v, s')) ∧
      (∀ f, f ≤ n → ∀ depth xs acc step env₁ env₂ v s rvinit rvxs,
        env₁.length = depth → evalLoop f xs acc step B (env₁ ++ env₂) = some (v, s) →
        max (maxEnv (env₁ ++ env₂)) acc.length + s ≤ Bnd →
        (∀ q ∈ collectLoopQueries f xs acc step B (env₁ ++ env₂), certTableLookup q tbl = some (B q)) →
        ∃ s', s' ≤ s * K ∧
          evalLoop (s * K) xs (true :: acc)
            (.ite (.var 1) (.letE (.unary .tailW (.var 1))
              (.letE (.var 1) (shiftVarsN 4 2 (substOracleTable (depth + 2) step)))) (.const []))
            emptyOracle (rvinit :: rvxs :: env₁ ++ [t] ++ env₂) =
            some (true :: v, s')) by
    intro f; exact (h f).1 f (le_refl _)
  intro n; induction n with
  | zero =>
      refine ⟨fun f hf _ _ _ _ _ _ _ he _ _ => ?_, fun f hf _ xs _ _ _ _ _ _ _ _ _ he _ _ => ?_⟩
      · have h0 : f = 0 := by omega
        subst h0; simp [evalProg] at he
      · have h0 : f = 0 := by omega
        subst h0; cases xs with
        | nil => simp [evalLoop] at he; rcases he with ⟨rfl, rfl⟩; exact ⟨0, by simp, by simp [evalLoop]⟩
        | cons _ _ => simp [evalLoop] at he
  | succ n ih =>
      have hloop : ∀ f, f ≤ n + 1 → ∀ depth xs acc step env₁ env₂ v s rvinit rvxs,
          env₁.length = depth → evalLoop f xs acc step B (env₁ ++ env₂) = some (v, s) →
          max (maxEnv (env₁ ++ env₂)) acc.length + s ≤ Bnd →
          (∀ q ∈ collectLoopQueries f xs acc step B (env₁ ++ env₂), certTableLookup q tbl = some (B q)) →
          ∃ s', s' ≤ s * K ∧
            evalLoop (s * K) xs (true :: acc)
              (.ite (.var 1) (.letE (.unary .tailW (.var 1))
                (.letE (.var 1) (shiftVarsN 4 2 (substOracleTable (depth + 2) step)))) (.const []))
              emptyOracle (rvinit :: rvxs :: env₁ ++ [t] ++ env₂) =
              some (true :: v, s') := by
        intro f hf depth xs acc step env₁ env₂ v s rvinit rvxs hlen he hbnd hcov
        cases xs with
        | nil => simp [evalLoop] at he; rcases he with ⟨rfl, rfl⟩; exact ⟨0, by simp, by simp [evalLoop]⟩
        | cons b bs =>
            cases f with
            | zero => simp [evalLoop] at he
            | succ g =>
                simp only [evalLoop] at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]
                rename_i _ acc' s₁ h1 _ vr s₂ h2
                simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
                simp only [collectLoopQueries, h1, List.mem_append] at hcov
                have hm1 : maxEnv (([b] :: acc :: env₁) ++ env₂) + s₁ ≤ Bnd := by
                  simp only [List.cons_append, maxEnv, List.length_singleton]; omega
                have hacc' : acc'.length ≤ max (maxEnv (env₁ ++ env₂)) acc.length + s₁ + 1 := by
                  have := evalProg_length_le h1; simp only [maxEnv, List.length_singleton] at this; omega
                rcases ih.1 g (by omega) (depth + 2) step ([b] :: acc :: env₁) env₂ acc' s₁
                  (by simp [hlen]) (by simpa [List.cons_append] using h1) hm1
                  (fun q hq => hcov q (Or.inl (by simpa [List.cons_append] using hq))) with ⟨s₁', hs₁', he₁'⟩
                rcases ih.2 (g - s₁) (by omega) depth bs acc' step env₁ env₂ vr s₂ rvinit rvxs hlen h2
                  (by omega) (fun q hq => hcov q (Or.inr hq)) with ⟨s₂', hs₂', he₂'⟩
                let envL := [b] :: (true :: acc) :: rvinit :: rvxs :: env₁ ++ [t] ++ env₂
                have hsh := evalProg_shiftVarsN (s₁ * K) 4 2 (substOracleTable (depth + 2) step)
                  emptyOracle [[b], acc] [[b], true :: acc, rvinit, rvxs] (env₁ ++ [t] ++ env₂) rfl rfl
                simp only [List.cons_append, List.nil_append] at hsh
                have hbody : evalProg (s₁ * K) (shiftVarsN 4 2 (substOracleTable (depth + 2) step))
                    emptyOracle ([b] :: acc :: envL) = some (true :: acc', s₁') := by
                  simpa [envL, List.cons_append] using hsh.trans he₁'
                have hlet2 := evalProg_letE_of (f := s₁ * K + 3)
                  (evalProg_var_of (f := 1) (by omega) 1 emptyOracle (acc :: envL))
                  (by simpa [envL] using hbody) (by omega)
                have htail : evalProg 2 (.unary .tailW (.var 1)) emptyOracle envL = some (acc, 2) := by
                  simpa [envL, evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                    (evalProg_var_of (f := 1) (by omega) 1 emptyOracle envL) (by omega)
                have hlet1 := evalProg_letE_of (f := s₁ * K + 6) htail hlet2 (by omega)
                have hstep := evalProg_ite_of (f := s₁ * K + 10) (f' := .const [])
                  (evalProg_var_of (f := 1) (by omega) 1 emptyOracle envL)
                  (by simpa [envL, wordToBool] using hlet1) (by omega)
                have hres := evalLoop_cons_of (f := (s₁ + s₂ + 1) * K) hstep he₂' (by nlinarith)
                exact ⟨_, evalLoop_steps_le_fuel hres, hres⟩
      refine ⟨fun f hf depth p env₁ env₂ v s hlen he hbnd hcov => ?_, hloop⟩
      cases f with
      | zero => simp [evalProg] at he
      | succ g =>
          cases p with
          | var idx =>
              simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have hv : evalProg 1 (.var (if idx < depth then idx else idx + 1)) emptyOracle
                  (env₁ ++ [t] ++ env₂) = some ((env₁ ++ env₂).getD idx [], 1) := by
                have h0 := evalProg_var_of (f := 1) (by omega) (if idx < depth then idx else idx + 1)
                  emptyOracle (env₁ ++ [t] ++ env₂)
                rw [h0]; congr 2; split
                · rename_i hlt
                  simp [List.getD_eq_getElem?_getD, List.append_assoc,
                    List.getElem?_append_left (by omega : idx < env₁.length)]
                · rename_i hge
                  have h1' : env₁.length ≤ idx := by omega
                  have h2' : (env₁ ++ [t]).length ≤ idx + 1 := by simp [hlen]; omega
                  have hsub : idx + 1 - (env₁ ++ [t]).length = idx - env₁.length := by simp [hlen]
                  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right h2', List.getElem?_append_right h1', hsub]
              have hres := evalProg_unary_of (op := .consBit true) (f := 1 * K) hv (by omega)
              exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [substOracleTable, evalUnaryOp] using hres⟩
          | const w =>
              simp only [evalProg] at he; split at he <;> [skip; simp at he]
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              have hc := evalProg_const_of (w := w) (f := w.length + 1) (le_refl _) emptyOracle (env₁ ++ [t] ++ env₂)
              have hres := evalProg_unary_of (op := .consBit true) (f := (w.length + 1) * K) hc (by nlinarith)
              exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [substOracleTable, evalUnaryOp] using hres⟩
          | unary op e =>
              simp only [evalProg] at he; split at he <;> [simp at he; skip]
              rename_i _ v₁ s₁ h1; simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              rcases ih.1 g (by omega) depth e env₁ env₂ v₁ s₁ hlen h1 (by omega)
                (by simpa [collectQueries] using hcov) with ⟨s₁', _, he₁'⟩
              let envU := (true :: v₁) :: env₁ ++ [t] ++ env₂
              have hbody : evalProg 4 (.unary (.consBit true) (.unary op (.unary .tailW (.var 0))))
                  emptyOracle envU = some (true :: evalUnaryOp op v₁, 4) := by
                have u1 := evalProg_unary_of (op := .tailW) (f := 2) (evalProg_var_of (f :=
                  1) (by omega) 0 emptyOracle envU) (by omega)
                have u2 := evalProg_unary_of (op := op) (f := 3) u1 (by omega)
                simpa [envU, evalUnaryOp] using evalProg_unary_of (op := .consBit true) (f := 4) u2 (by omega)
              have hres := evalProg_bindSome_of (f := (s₁ + 1) * K) he₁' hbody (by nlinarith)
              exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [substOracleTable] using hres⟩
          | binary op e₁ e₂ =>
              simp only [evalProg] at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ v₁ s₁ h1 _ v₂ s₂ h2; split at he <;> [skip; simp at he]
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              simp only [collectQueries, h1, List.mem_append] at hcov
              rcases ih.1 g (by omega) depth e₁ env₁ env₂ v₁ s₁ hlen h1 (by omega)
                (fun q hq => hcov q (Or.inl hq)) with ⟨s₁', _, he₁'⟩
              rcases ih.1 (g - s₁) (by omega) depth e₂ env₁ env₂ v₂ s₂ hlen h2 (by omega)
                (fun q hq => hcov q (Or.inr hq)) with ⟨s₂', _, he₂'⟩
              have hsh := evalProg_shiftVarsN (s₂ * K) 1 0 (substOracleTable depth e₂)
                emptyOracle [] [true :: v₁] (env₁ ++ [t] ++ env₂) rfl rfl
              simp only [List.nil_append, List.singleton_append] at hsh
              let envB := (true :: v₂) :: (true :: v₁) :: env₁ ++ [t] ++ env₂
              have hbody : evalProg (binOpCost op v₁ v₂ + 10)
                  (.unary (.consBit true) (.binary op (.unary .tailW (.var 1)) (.unary .tailW (.var 0))))
                  emptyOracle envB = some (true :: evalBinOp op v₁ v₂, 2 + 2 + binOpCost op v₁ v₂ + 1 + 1) := by
                have u1 := evalProg_unary_of (op := .tailW) (f := 2) (evalProg_var_of (f :=
                  1) (by omega) 1 emptyOracle envB) (by omega)
                have u2 := evalProg_unary_of (op := .tailW) (f := 2) (evalProg_var_of (f :=
                  1) (by omega) 0 emptyOracle envB) (by omega)
                have hb := evalProg_binary_of (op := op) (f :=
                  binOpCost op v₁ v₂ + 8) u1 u2 (by simp [envB, evalUnaryOp]; omega)
                simpa [envB, evalUnaryOp] using evalProg_unary_of (op := .consBit true) (f :=
                  binOpCost op v₁ v₂ + 10) hb (by omega)
              have hin := evalProg_bindSome_of (f := s₂ * K + binOpCost op v₁ v₂ + 16)
                (hsh.trans he₂') hbody (by omega)
              have hres := evalProg_bindSome_of (f := (s₁ + s₂ + binOpCost op v₁ v₂ + 1) * K)
                he₁' hin (by nlinarith)
              exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [substOracleTable] using hres⟩
          | ite c tbr fbr =>
              simp only [evalProg] at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ vc s₁ h1 _ vr s₂ h2
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              simp only [collectQueries, h1, List.mem_append] at hcov
              rcases ih.1 g (by omega) depth c env₁ env₂ vc s₁ hlen h1 (by omega)
                (fun q hq => hcov q (Or.inl hq)) with ⟨s₁', _, he₁'⟩
              rcases ih.1 (g - s₁) (by omega) depth _ env₁ env₂ vr s₂ hlen h2 (by omega)
                (fun q hq => hcov q (Or.inr hq)) with ⟨s₂', _, he₂'⟩
              let envI := (true :: vc) :: env₁ ++ [t] ++ env₂
              have htc : evalProg 2 (.unary .tailW (.var 0)) emptyOracle envI = some (vc, 2) := by
                simpa [envI, evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 0 emptyOracle envI) (by omega)
              have hsh := evalProg_shiftVarsN (s₂ * K) 1 0
                (substOracleTable depth (if wordToBool vc then tbr else fbr))
                emptyOracle [] [true :: vc] (env₁ ++ [t] ++ env₂) rfl rfl
              simp only [List.nil_append, List.singleton_append] at hsh
              have hbr_eq : (if wordToBool vc then shiftVarsN 1 0 (substOracleTable depth tbr)
                  else shiftVarsN 1 0 (substOracleTable depth fbr)) =
                  shiftVarsN 1 0 (substOracleTable depth (if wordToBool vc then tbr else fbr)) := by
                cases wordToBool vc <;> rfl
              have hite := evalProg_ite_of (f := s₂ * K + 4) htc
                (by rw [hbr_eq]; exact hsh.trans he₂') (by omega)
              have hres := evalProg_bindSome_of (f := (s₁ + s₂ + 1) * K) he₁' hite (by nlinarith)
              exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [substOracleTable] using hres⟩
          | letE e body =>
              simp only [evalProg] at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]
              rename_i _ ve s₁ h1 _ vr s₂ h2
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              simp only [collectQueries, h1, List.mem_append] at hcov
              rcases ih.1 g (by omega) depth e env₁ env₂ ve s₁ hlen h1 (by omega)
                (fun q hq => hcov q (Or.inl hq)) with ⟨s₁', _, he₁'⟩
              have hve : maxEnv ((ve :: env₁) ++ env₂) + s₂ ≤ Bnd := by
                have := evalProg_length_le h1; simp only [List.cons_append, maxEnv]; omega
              rcases ih.1 (g - s₁) (by omega) (depth + 1) body (ve :: env₁) env₂ vr s₂
                (by simp [hlen]) (by simpa [List.cons_append] using h2) hve
                (fun q hq => hcov q (Or.inr (by simpa [List.cons_append] using hq))) with ⟨s₂', _, he₂'⟩
              let envL := (true :: ve) :: env₁ ++ [t] ++ env₂
              have hte : evalProg 2 (.unary .tailW (.var 0)) emptyOracle envL = some (ve, 2) := by
                simpa [envL, evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 0 emptyOracle envL) (by omega)
              have hsh := evalProg_shiftVarsN (s₂ * K) 1 1 (substOracleTable (depth + 1) body)
                emptyOracle [ve] [true :: ve] (env₁ ++ [t] ++ env₂) rfl rfl
              simp only [List.cons_append, List.nil_append] at hsh
              have hlet := evalProg_letE_of (f := s₂ * K + 4) hte
                (by simpa [envL, List.cons_append] using hsh.trans he₂') (by omega)
              have hres := evalProg_bindSome_of (f := (s₁ + s₂ + 1) * K) he₁' hlet (by nlinarith)
              exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [substOracleTable] using hres⟩
          | loopBits xs init step =>
              simp only [evalProg] at he
              split at he <;> [simp at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]]
              rename_i _ vxs s₁ h1 _ vinit s₂ h2 _ vr s₃ h3
              simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              simp only [collectQueries, h1, h2, List.mem_append] at hcov
              rcases ih.1 g (by omega) depth xs env₁ env₂ vxs s₁ hlen h1 (by omega)
                (fun q hq => hcov q (Or.inl (Or.inl hq))) with ⟨s₁', _, he₁'⟩
              rcases ih.1 (g - s₁) (by omega) depth init env₁ env₂ vinit s₂ hlen h2 (by omega)
                (fun q hq => hcov q (Or.inl (Or.inr hq))) with ⟨s₂', _, he₂'⟩
              have hvinit : max (maxEnv (env₁ ++ env₂)) vinit.length + s₃ ≤ Bnd := by
                have := evalProg_length_le h2; omega
              rcases ih.2 (g - s₁ - s₂) (by omega) depth vxs vinit step env₁ env₂ vr s₃
                (true :: vinit) (true :: vxs) hlen h3 hvinit
                (fun q hq => hcov q (Or.inr hq)) with ⟨s₃', _, he₃'⟩
              let envLB := (true :: vinit) :: (true :: vxs) :: env₁ ++ [t] ++ env₂
              have htx : evalProg 2 (.unary .tailW (.var 1)) emptyOracle envLB = some (vxs, 2) := by
                simpa [envLB, evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 1 emptyOracle envLB) (by omega)
              have hti := evalProg_var_of (f := 1) (by omega) 0 emptyOracle envLB
              have hlb := evalProg_loopBits_of (f := s₃ * K + 6) htx (by simpa [envLB] using hti) he₃' (by omega)
              have hsh := evalProg_shiftVarsN (s₂ * K) 1 0 (substOracleTable depth init)
                emptyOracle [] [true :: vxs] (env₁ ++ [t] ++ env₂) rfl rfl
              simp only [List.nil_append, List.singleton_append] at hsh
              have hin := evalProg_bindSome_of (f := s₂ * K + s₃ * K + 12) (hsh.trans he₂') hlb (by omega)
              have hres := evalProg_bindSome_of (f := (s₁ + s₂ + s₃ + 1) * K) he₁' hin (by nlinarith)
              exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [substOracleTable] using hres⟩
          | oracleQuery q =>
              simp only [evalProg] at he; split at he <;> [simp at he; skip]
              rename_i _ vq s₁ h1; simp only [Option.some.injEq, Prod.mk.injEq] at he; rcases he with ⟨rfl, rfl⟩
              simp only [collectQueries, h1, List.mem_cons] at hcov
              rcases ih.1 g (by omega) depth q env₁ env₂ vq s₁ hlen h1 (by omega)
                (fun w hw => hcov w (Or.inr hw)) with ⟨s₁', _, he₁'⟩
              have hvq : vq.length ≤ Bnd := by have := evalProg_length_le h1; omega
              have hlk : certTableLookup vq tbl = some (B vq) := hcov vq (Or.inl rfl)
              let envQ := (true :: vq) :: env₁ ++ [t] ++ env₂
              have hvar : envQ.getD (depth + 1) [] = t := by
                have hlen1 : ((true :: vq) :: env₁).length = depth + 1 := by simp [hlen]
                rw [show envQ = ((true :: vq) :: env₁) ++ (t :: env₂) by simp [envQ, List.append_assoc]]
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen1, Nat.sub_self]; rfl
              have h1' : evalProg 2 (.unary .tailW (.var 0)) emptyOracle envQ = some (vq, 2) := by
                simpa [envQ, evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 0 emptyOracle envQ) (by omega)
              have h2' := evalProg_var_of (f := 1) (by omega) (depth + 1) emptyOracle envQ
              rw [hvar] at h2'
              have hpr := evalProg_binary_of (op := .pairW) (f := 2 * Bnd + t.length + 10) h1' h2'
                (by simp [binOpCost]; omega)
              rcases evalProg_lookupTable vq tbl emptyOracle [] with ⟨sl, hsl, hlu⟩
              rw [hlk] at hlu
              have hlu' : evalProg ((t.length + 1) * (10 * t.length + 2 * Bnd + 60))
                  (clampVars 1 lookupTableProg) emptyOracle (pairWord vq t :: envQ) = some ([true, B vq], sl) := by
                rw [evalProg_clamp1_cons]
                exact evalProg_mono (by nlinarith) hlu
              have hlet := evalProg_letE_of
                (f := (t.length + 1) * (10 * t.length + 2 * Bnd + 60) + 2 * Bnd + t.length + 14)
                (by simpa [evalBinOp] using hpr) hlu' (by omega)
              have hKge : (t.length + 1) * (10 * t.length + 2 * Bnd + 60) + 2 * Bnd + t.length + 20 ≤ K := by
                dsimp only [K]; nlinarith
              have hres := evalProg_bindSome_of (f := (s₁ + 1) * K) he₁' hlet (by nlinarith)
              exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [substOracleTable] using hres⟩
          | simProg c a b =>
              simp only [evalProg] at he
              split at he <;> [simp at he; split at he <;> [simp at he; split at he <;> [simp at he; skip]]]
              rename_i _ vc s₁ h1 _ va s₂ h2 _ vb s₃ h3; split at he <;> [skip; simp at he]
              simp only [collectQueries, h1, h2, List.mem_append] at hcov
              have hs_eq : s = s₁ + s₂ + s₃ + vb.length + 1 := by
                cases h4 : evalProg vb.length (decodeProg (bitsToNat vc)) emptyOracle [va] <;> (
                  simp only [h4, Option.some.injEq, Prod.mk.injEq] at he; omega)
              rcases ih.1 g (by omega) depth c env₁ env₂ vc s₁ hlen h1 (by omega)
                (fun q hq => hcov q (Or.inl (Or.inl hq))) with ⟨s₁', _, he₁'⟩
              rcases ih.1 (g - s₁) (by omega) depth a env₁ env₂ va s₂ hlen h2 (by omega)
                (fun q hq => hcov q (Or.inl (Or.inr hq))) with ⟨s₂', _, he₂'⟩
              rcases ih.1 (g - s₁ - s₂) (by omega) depth b env₁ env₂ vb s₃ hlen h3 (by omega)
                (fun q hq => hcov q (Or.inr hq)) with ⟨s₃', _, he₃'⟩
              have hsh1 := evalProg_shiftVarsN (s₂ * K) 1 0 (substOracleTable depth a)
                emptyOracle [] [true :: vc] (env₁ ++ [t] ++ env₂) rfl rfl
              simp only [List.nil_append, List.singleton_append] at hsh1
              have hsh2 := evalProg_shiftVarsN (s₃ * K) 2 0 (substOracleTable depth b)
                emptyOracle [] [true :: va, true :: vc] (env₁ ++ [t] ++ env₂) rfl rfl
              simp only [List.nil_append, List.cons_append] at hsh2
              let envS := (true :: vb) :: (true :: va) :: (true :: vc) :: env₁ ++ [t] ++ env₂
              have hc' : evalProg 2 (.unary .tailW (.var 2)) emptyOracle envS = some (vc, 2) := by
                simpa [envS, evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 2 emptyOracle envS) (by omega)
              have ha' : evalProg 2 (.unary .tailW (.var 1)) emptyOracle envS = some (va, 2) := by
                simpa [envS, evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 1 emptyOracle envS) (by omega)
              have hb' : evalProg 2 (.unary .tailW (.var 0)) emptyOracle envS = some (vb, 2) := by
                simpa [envS, evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
                  (evalProg_var_of (f := 1) (by omega) 0 emptyOracle envS) (by omega)
              have hsim := evalProg_simProg_of (f := vb.length + 10) hc' ha' hb' (by omega)
              cases h4 : evalProg vb.length (decodeProg (bitsToNat vc)) emptyOracle [va] with
              | none =>
                  rw [h4] at he hsim; simp only [Option.some.injEq, Prod.mk.injEq] at he
                  rcases he with ⟨rfl, rfl⟩
                  have hcons := evalProg_unary_of (op := .consBit true) (f := vb.length + 12) hsim (by omega)
                  have hb3 := evalProg_bindSome_of (f := s₃ * K + vb.length + 18) (hsh2.trans he₃') hcons (by omega)
                  have hb2 := evalProg_bindSome_of (f :=
                    (s₂ + s₃) * K + vb.length + 24) (hsh1.trans he₂') hb3 (by nlinarith)
                  have hres := evalProg_bindSome_of (f := (s₁ + s₂ + s₃ + vb.length + 1) * K) he₁' hb2 (by nlinarith)
                  exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [substOracleTable, evalUnaryOp] using hres⟩
              | some pr =>
                  rcases pr with ⟨res, _⟩; rw [h4] at he hsim; simp only [Option.some.injEq, Prod.mk.injEq] at he
                  rcases he with ⟨rfl, rfl⟩
                  have hcons := evalProg_unary_of (op := .consBit true) (f := vb.length + 12) hsim (by omega)
                  have hb3 := evalProg_bindSome_of (f := s₃ * K + vb.length + 18) (hsh2.trans he₃') hcons (by omega)
                  have hb2 := evalProg_bindSome_of (f :=
                    (s₂ + s₃) * K + vb.length + 24) (hsh1.trans he₂') hb3 (by nlinarith)
                  have hres := evalProg_bindSome_of (f := (s₁ + s₂ + s₃ + vb.length + 1) * K) he₁' hb2 (by nlinarith)
                  exact ⟨_, (evalProg_steps_le_fuel hres).2, by simpa [substOracleTable, evalUnaryOp] using hres⟩

/-- Pure lookup in a certified table built from a query list always hits every member of the list. -/
private theorem certTableLookup_map_mem (B : Oracle) (f : Word → Word) (qs : List Word)
    {q : Word} (hq : q ∈ qs) :
    certTableLookup q (qs.map fun w => (w, B w, f w)) = some (B q) := by
  induction qs with
  | nil => cases hq
  | cons a rest ih =>
      simp only [List.map_cons, certTableLookup]
      cases hcmp : (a == q) with
      | true =>
          have heq : a = q := eq_of_beq hcmp
          subst heq; rfl
      | false =>
          rcases List.mem_cons.mp hq with rfl | hr
          · simp at hcmp
          · exact ih hr

/-- Stepping helper for `isPairProg e` on any expression evaluating to `v`. -/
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

/-- Single loop-step program for `verifyCertsProg`. -/
def verifyCertsStep (q1 q0 : OracleProg) : OracleProg :=
  .ite (.sndE (.var 1))
    (.letE (.fstE (.var 1))
      (.ite (.eqWord (.var 0) (.const []))
        (.pairE (.const []) (.const [true]))
        (.ite (isPairProg (.var 0))
          (.ite (isPairProg (.fstE (.var 0)))
            (.ite (isPairProg (.fstE (.fstE (.var 0))))
              (.ite (.eqWord (.sndE (.fstE (.fstE (.var 0)))) (.const [true]))
                (.ite (.letE (.pairE (.fstE (.fstE (.fstE (.var 0)))) (.sndE (.fstE (.var 0))))
                    (clampVars 1 q1))
                  (.pairE (.sndE (.var 0)) (.const [true]))
                  (.pairE (.const []) (.const [])))
                (.ite (.eqWord (.sndE (.fstE (.fstE (.var 0)))) (.const [false]))
                  (.ite (.letE (.pairE (.fstE (.fstE (.fstE (.var 0)))) (.sndE (.fstE (.var 0))))
                      (clampVars 1 q0))
                    (.pairE (.sndE (.var 0)) (.const [true]))
                    (.pairE (.const []) (.const [])))
                  (.pairE (.const []) (.const []))))
              (.pairE (.const []) (.const [])))
            (.pairE (.const []) (.const [])))
          (.pairE (.const []) (.const [])))))
    (.pairE (.const []) (.const []))

/-- Oracle program verifying that every entry of `var 0` is a well-formed certified triple
`pairWord (pairWord q [b]) c` validated by `q1` (when `b = true`) or `q0` (when `b = false`),
ending with an empty remainder. -/
def verifyCertsProg (q1 q0 : OracleProg) : OracleProg :=
  .letE (.loopBits (.var 0) (.pairE (.var 0) (.const [true])) (verifyCertsStep q1 q0))
    (.ite (.eqWord (.fstE (.var 0)) (.const [])) (.sndE (.var 0)) (.const []))

private theorem evalLoop_verifyCerts_false (xs rem : Word) (q1 q0 : OracleProg) (C : Oracle)
    (env : List Word) :
    ∃ s, s ≤ xs.length * 14 ∧
      evalLoop (xs.length * 14) xs (pairWord rem []) (verifyCertsStep q1 q0) C env =
        some (pairWord (if xs = [] then rem else []) [], s) := by
  induction xs generalizing rem with
  | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
  | cons b bs ih =>
      let env1 := [b] :: pairWord rem [] :: env
      have hsnd : evalProg 2 (.sndE (.var 1)) C env1 = some ([], 2) := by
        simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
          (evalProg_var_of (f := 1) (by omega) 1 C env1) (by omega)
      have hfail := evalProg_binary_of (op := .pairW) (f := 6)
        (evalProg_const_of (w := []) (f := 1) (by simp) C env1)
        (evalProg_const_of (w := []) (f := 1) (by simp) C env1) (by simp [binOpCost])
      have hstep : ∃ s₁, evalProg 12 (verifyCertsStep q1 q0) C env1 = some (pairWord [] [], s₁) :=
        ⟨_, by simpa [verifyCertsStep] using
          evalProg_ite_of (f := 12) (t := _) hsnd (by simpa [wordToBool, evalBinOp] using hfail) (by omega)⟩
      rcases hstep with ⟨s₁, hstep⟩
      rcases ih [] with ⟨s₂, _, he₂⟩
      have hres := evalLoop_cons_of (f := (bs.length + 1) * 14) hstep he₂ (by nlinarith)
      refine ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, ?_⟩
      cases bs <;> simpa [List.length_cons, env1] using hres

private theorem evalStep_verifyCerts
    {q1 q0 : OracleProg} {pb1 pb0 : PolyBound} {C : Oracle} {Chk1 Chk0 : Lang}
    (h1 : DecidesInPoly q1 C pb1 Chk1) (h0 : DecidesInPoly q0 C pb0 Chk0)
    (M : Nat) (b : Bool) (rem : Word) (env : List Word) (hrem : rem.length ≤ M) :
    let stepCost := (pb1.add pb0).eval (2 * M + 1) + 40 * M + 160
    (rem = [] ∧ ∃ s, evalProg stepCost (verifyCertsStep q1 q0) C ([b] :: pairWord rem [true] :: env) =
        some (pairWord [] [true], s)) ∨
    (∃ (q : Word) (ans : Bool) (c tl : Word) (s : Nat), rem = pairWord (pairWord (pairWord q [ans]) c) tl ∧
      (if ans then Chk1 else Chk0) (pairWord q c) = true ∧ tl.length < rem.length ∧
      evalProg stepCost (verifyCertsStep q1 q0) C ([b] :: pairWord rem [true] :: env) =
        some (pairWord tl [true], s)) ∨
    ((rem ≠ [] ∧ ∀ (q : Word) (ans : Bool) (c tl : Word), rem = pairWord (pairWord (pairWord q [ans]) c) tl →
        (if ans then Chk1 else Chk0) (pairWord q c) = false) ∧
      ∃ s, evalProg stepCost (verifyCertsStep q1 q0) C ([b] :: pairWord rem [true] :: env) =
        some (pairWord [] [], s)) := by
  intro stepCost
  let env1 := [b] :: pairWord rem [true] :: env
  let env2 := rem :: env1
  have hsnd : evalProg 2 (.sndE (.var 1)) C env1 = some ([true], 2) := by
    simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 1 C env1) (by omega)
  have hfst : evalProg 2 (.fstE (.var 1)) C env1 = some (rem, 2) := by
    simpa [env1, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 1 C env1) (by omega)
  have heqNil := evalProg_binary_of (op := .eqWord) (f := M + 6)
    (evalProg_var_of (f := 1) (by omega) 0 C env2)
    (evalProg_const_of (w := []) (f := 1) (by simp) C env2) (by simp [binOpCost])
  simp only [env2, List.getD_cons_zero] at heqNil
  have hfail := evalProg_binary_of (op := .pairW) (f := 6)
    (evalProg_const_of (w := []) (f := 1) (by simp) C env2)
    (evalProg_const_of (w := []) (f := 1) (by simp) C env2) (by simp [binOpCost])
  simp only [evalBinOp] at hfail
  let failE : OracleProg := .pairE (.const []) (.const [])
  let okNilE : OracleProg := .pairE (.const []) (.const [true])
  let okTlE : OracleProg := .pairE (.sndE (.var 0)) (.const [true])
  let brT : OracleProg :=
    .ite (.letE (.pairE (.fstE (.fstE (.fstE (.var 0)))) (.sndE (.fstE (.var 0)))) (clampVars 1 q1))
      okTlE failE
  let brF : OracleProg :=
    .ite (.letE (.pairE (.fstE (.fstE (.fstE (.var 0)))) (.sndE (.fstE (.var 0)))) (clampVars 1 q0))
      okTlE failE
  let b3F : OracleProg := .ite (.eqWord (.sndE (.fstE (.fstE (.var 0)))) (.const [false])) brF failE
  let b3 : OracleProg := .ite (.eqWord (.sndE (.fstE (.fstE (.var 0)))) (.const [true])) brT b3F
  let b2 : OracleProg := .ite (isPairProg (.fstE (.fstE (.var 0)))) b3 failE
  let b1 : OracleProg := .ite (isPairProg (.fstE (.var 0))) b2 failE
  have hwrap : ∀ {fb sb res}, evalProg fb
        (.ite (.eqWord (.var 0) (.const [])) okNilE (.ite (isPairProg (.var 0)) b1 failE))
        C env2 = some (res, sb) →
      fb + 10 ≤ stepCost →
      ∃ s, evalProg stepCost (verifyCertsStep q1 q0) C env1 = some (res, s) := by
    intro fb sb res hbody hfb
    have hlet := evalProg_letE_of (f := fb + 4) hfst hbody (by omega)
    have hst := evalProg_ite_of (f := stepCost) (f' := failE) hsnd
      (by simpa [wordToBool] using hlet) (by omega)
    exact ⟨_, hst⟩
  by_cases hnil : rem = []
  · left; refine ⟨hnil, ?_⟩
    have hok := evalProg_binary_of (op := .pairW) (f := 8)
      (evalProg_const_of (w := []) (f := 1) (by simp) C env2)
      (evalProg_const_of (w := [true]) (f := 2) (by simp) C env2) (by simp [binOpCost])
    simp only [evalBinOp] at hok
    have hbt : wordToBool (evalBinOp .eqWord rem []) = true := by simp [evalBinOp, hnil, wordToBool]
    exact hwrap (evalProg_ite_of (f := M + 16) (t := okNilE) (f' := .ite (isPairProg (.var 0)) b1 failE) heqNil
      (by rw [hbt]; exact hok) (by omega)) (by dsimp only [stepCost]; omega)
  · have hneB : (rem == []) = false := Bool.eq_false_iff.mpr fun ht => hnil (eq_of_beq ht)
    have hv0 := evalProg_var_of (f := 1) (by omega) 0 C env2
    rcases evalProg_isPair_of hv0 with ⟨_, _, hisp0⟩
    simp only [env2, List.getD_cons_zero] at hisp0
    have hisp0M : evalProg (7 * M + 20) (isPairProg (.var 0)) C env2 =
        some ([pairWord (fstWord rem) (sndWord rem) == rem], _) :=
      evalProg_mono (by omega) hisp0
    cases hu0 : unpairWord rem with
    | none =>
        right; right
        refine ⟨⟨hnil, fun q ans c tl heq => by rw [heq, unpairWord_pairWord] at hu0; cases hu0⟩, ?_⟩
        have hbf0 : (pairWord (fstWord rem) (sndWord rem) == rem) = false :=
          Bool.eq_false_iff.mpr fun ht => by rcases (isPair_iff rem).mp ht with ⟨_, _, hu'⟩; rw [hu0] at hu'; cases hu'
        have hi0 := evalProg_ite_of (f := 7 * M + 32) (t := b1) hisp0M
          (by simpa [wordToBool, hbf0] using hfail) (by omega)
        have htop := evalProg_ite_of (f := 8 * M + 42) (t := okNilE)
          heqNil (by simpa [evalBinOp, wordToBool, hneB] using hi0) (by omega)
        exact hwrap htop (by dsimp only [stepCost]; omega)
    | some p0 =>
        rcases p0 with ⟨hd, tl⟩
        have hrem_eq : rem = pairWord hd tl := unpairWord_sound hu0
        have hbt0 : (pairWord (fstWord rem) (sndWord rem) == rem) = true := (isPair_iff rem).mpr ⟨hd, tl, hu0⟩
        have hhd_len : hd.length < rem.length := by rw [hrem_eq, pairWord_length]; omega
        have htl_len : tl.length < rem.length := sndWord_length_lt_of_unpair hu0
        have hhdE : evalProg 2 (.fstE (.var 0)) C env2 = some (hd, 2) := by
          simpa [env2, evalUnaryOp, hrem_eq] using evalProg_unary_of (op := .fstW) (f := 2) hv0 (by omega)
        rcases evalProg_isPair_of hhdE with ⟨_, _, hisp1⟩
        have hisp1M : evalProg (7 * M + 22) (isPairProg (.fstE (.var 0))) C env2 =
            some ([pairWord (fstWord hd) (sndWord hd) == hd], _) :=
          evalProg_mono (by omega) hisp1
        cases hu1 : unpairWord hd with
        | none =>
            right; right
            refine ⟨⟨hnil, fun q ans c tl' heq => by
              have ⟨hh, _⟩ := pairWord_inj (hrem_eq.symm.trans heq)
              rw [hh, unpairWord_pairWord] at hu1; cases hu1⟩, ?_⟩
            have hbf1 : (pairWord (fstWord hd) (sndWord hd) == hd) = false :=
              Bool.eq_false_iff.mpr fun ht => by
                rcases (isPair_iff hd).mp ht with ⟨_, _, hu'⟩; rw [hu1] at hu'; cases hu'
            have hi1 := evalProg_ite_of (f := 7 * M + 34) (t := b2) hisp1M
              (by simpa [wordToBool, hbf1] using hfail) (by omega)
            have hi0 := evalProg_ite_of (f := 14 * M + 60) (f' := failE) hisp0M
              (by simpa [wordToBool, hbt0] using hi1) (by omega)
            have htop := evalProg_ite_of (f := 15 * M + 70) (t := okNilE) heqNil
              (by simpa [evalBinOp, wordToBool, hneB] using hi0) (by omega)
            exact hwrap htop (by dsimp only [stepCost]; omega)
        | some p1 =>
            rcases p1 with ⟨qb, c⟩
            have hhd_eq : hd = pairWord qb c := unpairWord_sound hu1
            have hbt1 : (pairWord (fstWord hd) (sndWord hd) == hd) = true := (isPair_iff hd).mpr ⟨qb, c, hu1⟩
            have hqb_len : qb.length < hd.length := by rw [hhd_eq, pairWord_length]; omega
            have hc_len : c.length < hd.length := sndWord_length_lt_of_unpair hu1
            have hqbE : evalProg 3 (.fstE (.fstE (.var 0))) C env2 = some (qb, 3) := by
              simpa [evalUnaryOp, hhd_eq] using evalProg_unary_of (op := .fstW) (f := 3) hhdE (by omega)
            rcases evalProg_isPair_of hqbE with ⟨_, _, hisp2⟩
            have hisp2M : evalProg (7 * M + 26) (isPairProg (.fstE (.fstE (.var 0)))) C env2 =
                some ([pairWord (fstWord qb) (sndWord qb) == qb], _) :=
              evalProg_mono (by omega) hisp2
            cases hu2 : unpairWord qb with
            | none =>
                right; right
                refine ⟨⟨hnil, fun q ans c' tl' heq => by
                  have ⟨hh, _⟩ := pairWord_inj (hrem_eq.symm.trans heq)
                  have ⟨hqb', _⟩ := pairWord_inj (hhd_eq.symm.trans hh)
                  rw [hqb', unpairWord_pairWord] at hu2; cases hu2⟩, ?_⟩
                have hbf2 : (pairWord (fstWord qb) (sndWord qb) == qb) = false :=
                  Bool.eq_false_iff.mpr fun ht => by
                    rcases (isPair_iff qb).mp ht with ⟨_, _, hu'⟩; rw [hu2] at hu'; cases hu'
                have hi2 := evalProg_ite_of (f := 7 * M + 38) (t := b3) hisp2M
                  (by simpa [wordToBool, hbf2] using hfail) (by omega)
                have hi1 := evalProg_ite_of (f := 14 * M + 66) (f' := failE) hisp1M
                  (by simpa [wordToBool, hbt1] using hi2) (by omega)
                have hi0 := evalProg_ite_of (f := 21 * M + 92) (f' := failE) hisp0M
                  (by simpa [wordToBool, hbt0] using hi1) (by omega)
                have htop := evalProg_ite_of (f := 22 * M + 102) (t := okNilE) heqNil
                  (by simpa [evalBinOp, wordToBool, hneB] using hi0) (by omega)
                exact hwrap htop (by dsimp only [stepCost]; omega)
            | some p2 =>
                rcases p2 with ⟨q, ansW⟩
                have hqb_eq : qb = pairWord q ansW := unpairWord_sound hu2
                have hbt2 : (pairWord (fstWord qb) (sndWord qb) == qb) = true := (isPair_iff qb).mpr ⟨q, ansW, hu2⟩
                have hq_len : q.length < qb.length := by rw [hqb_eq, pairWord_length]; omega
                have hans_len : ansW.length < qb.length := sndWord_length_lt_of_unpair hu2
                have hqc_len : (pairWord q c).length ≤ 2 * M + 1 := by
                  have h1' : hd.length = 2 * qb.length + 1 + c.length := by rw [hhd_eq, pairWord_length]; omega
                  rw [pairWord_length]; omega
                have hansE : evalProg 4 (.sndE (.fstE (.fstE (.var 0)))) C env2 = some (ansW, 4) := by
                  simpa [evalUnaryOp, hqb_eq] using evalProg_unary_of (op := .sndW) (f := 4) hqbE (by omega)
                have hqE : evalProg 4 (.fstE (.fstE (.fstE (.var 0)))) C env2 = some (q, 4) := by
                  simpa [evalUnaryOp, hqb_eq] using evalProg_unary_of (op := .fstW) (f := 4) hqbE (by omega)
                have hcE : evalProg 3 (.sndE (.fstE (.var 0))) C env2 = some (c, 3) := by
                  simpa [evalUnaryOp, hhd_eq] using evalProg_unary_of (op := .sndW) (f := 3) hhdE (by omega)
                have htlE : evalProg 2 (.sndE (.var 0)) C env2 = some (tl, 2) := by
                  simpa [env2, evalUnaryOp, hrem_eq] using evalProg_unary_of (op := .sndW) (f := 2) hv0 (by omega)
                have hqcE := evalProg_binary_of (op := .pairW) (f := 3 * M + 12) hqE hcE
                  (by simp [binOpCost]; omega)
                simp only [evalBinOp] at hqcE
                have hokTl := evalProg_binary_of (op := .pairW) (f := 2 * M + 10) htlE
                  (evalProg_const_of (w := [true]) (f := 2) (by simp) C env2) (by simp [binOpCost]; omega)
                simp only [evalBinOp] at hokTl
                have hcmpT := evalProg_binary_of (op := .eqWord) (f := M + 10) hansE
                  (evalProg_const_of (w := [true]) (f := 2) (by simp) C env2) (by simp [binOpCost])
                have hcmpF := evalProg_binary_of (op := .eqWord) (f := M + 10) hansE
                  (evalProg_const_of (w := [false]) (f := 2) (by simp) C env2) (by simp [binOpCost])
                have hpb1_le : pb1.eval (pairWord q c).length ≤ (pb1.add pb0).eval (2 * M + 1) := by
                  have h1' := pb1.eval_mono hqc_len; have ha := pb1.le_add pb0 (2 * M + 1); omega
                have hpb0_le : pb0.eval (pairWord q c).length ≤ (pb1.add pb0).eval (2 * M + 1) := by
                  have h1' := pb0.eval_mono hqc_len; have ha := pb1.le_add pb0 (2 * M + 1); omega
                have hclose : ∀ {fb sb res}, evalProg fb b3 C env2 = some (res, sb) →
                    fb + 22 * M + 104 ≤ stepCost →
                    ∃ s, evalProg stepCost (verifyCertsStep q1 q0) C env1 = some (res, s) := by
                  intro fb sb res hbi hfb
                  have hi2 := evalProg_ite_of (f := fb + 7 * M + 32) (f' := failE) hisp2M
                    (by simpa [wordToBool, hbt2] using hbi) (by omega)
                  have hi1 := evalProg_ite_of (f := fb + 14 * M + 60) (f' := failE) hisp1M
                    (by simpa [wordToBool, hbt1] using hi2) (by omega)
                  have hi0 := evalProg_ite_of (f := fb + 21 * M + 84) (f' := failE) hisp0M
                    (by simpa [wordToBool, hbt0] using hi1) (by omega)
                  have htop := evalProg_ite_of (f := fb + 22 * M + 94) (t := okNilE) heqNil
                    (by simpa [evalBinOp, wordToBool, hneB] using hi0) (by omega)
                  exact hwrap htop (by omega)
                cases hT : (ansW == [true]) with
                | true =>
                    have hans_eq : ansW = [true] := eq_of_beq hT
                    rcases h1 (pairWord q c) with ⟨v1, s1, hv1, hchk1⟩
                    have hq1' : evalProg ((pb1.add pb0).eval (2 * M + 1)) (clampVars 1 q1) C (pairWord q c :: env2) =
                        some (v1, s1) := by rw [evalProg_clamp1_cons]; exact evalProg_mono hpb1_le hv1
                    have hlet1 := evalProg_letE_of (f :=
                      (pb1.add pb0).eval (2 * M + 1) + 3 * M + 16) hqcE hq1' (by omega)
                    cases hcv : Chk1 (pairWord q c) with
                    | true =>
                        right; left
                        have hite1 := evalProg_ite_of (f := (pb1.add pb0).eval (2 * M + 1) + 5 * M + 28) (f' := failE)
                          hlet1 (by simpa [hchk1, hcv] using hokTl) (by omega)
                        have hbi := evalProg_ite_of (f := (pb1.add pb0).eval (2 * M + 1) + 6 * M + 40) (f' := b3F)
                          hcmpT (by simpa [evalBinOp, wordToBool, hT] using hite1) (by omega)
                        rcases hclose hbi (by dsimp only [stepCost]; omega) with ⟨s, hs⟩
                        exact ⟨q, true, c, tl, s, by rw [hrem_eq, hhd_eq, hqb_eq, hans_eq], hcv, htl_len, hs⟩
                    | false =>
                        right; right
                        have hite1 := evalProg_ite_of (f := (pb1.add pb0).eval (2 * M + 1) + 3 * M + 24) (t := okTlE)
                          hlet1 (by simpa [hchk1, hcv] using hfail) (by omega)
                        have hbi := evalProg_ite_of (f := (pb1.add pb0).eval (2 * M + 1) + 4 * M + 36) (f' := b3F)
                          hcmpT (by simpa [evalBinOp, wordToBool, hT] using hite1) (by omega)
                        refine ⟨⟨hnil, fun q' ans' c' tl' heq => ?_⟩, hclose hbi (by dsimp only [stepCost]; omega)⟩
                        have ⟨hh, _⟩ := pairWord_inj (hrem_eq.symm.trans heq)
                        have ⟨hqb', hc'⟩ := pairWord_inj (hhd_eq.symm.trans hh)
                        have ⟨hq', ha'⟩ := pairWord_inj (hqb_eq.symm.trans hqb')
                        rw [hans_eq] at ha'; cases ha'; subst hq'; subst hc'; exact hcv
                | false =>
                    cases hF : (ansW == [false]) with
                    | true =>
                        have hans_eq : ansW = [false] := eq_of_beq hF
                        rcases h0 (pairWord q c) with ⟨v0, s0, hv0, hchk0⟩
                        have hq0' : evalProg ((pb1.add pb0).eval (2 * M + 1)) (clampVars 1 q0) C
                          (pairWord q c :: env2) =
                            some (v0, s0) := by rw [evalProg_clamp1_cons]; exact evalProg_mono hpb0_le hv0
                        have hlet0 := evalProg_letE_of (f :=
                          (pb1.add pb0).eval (2 * M + 1) + 3 * M + 16) hqcE hq0' (by omega)
                        cases hcv : Chk0 (pairWord q c) with
                        | true =>
                            right; left
                            have hite0 := evalProg_ite_of (f := (pb1.add pb0).eval (2 * M + 1) + 5 * M + 28) (f' :=
                              failE)
                              hlet0 (by simpa [hchk0, hcv] using hokTl) (by omega)
                            have hbiF := evalProg_ite_of (f := (pb1.add pb0).eval (2 * M + 1) + 6 * M + 40) (f' :=
                              failE)
                              hcmpF (by simpa [evalBinOp, wordToBool, hF] using hite0) (by omega)
                            have hbi := evalProg_ite_of (f := (pb1.add pb0).eval (2 * M + 1) + 7 * M + 52) (t := brT)
                              hcmpT (by simpa [evalBinOp, wordToBool, hT] using hbiF) (by omega)
                            rcases hclose hbi (by dsimp only [stepCost]; omega) with ⟨s, hs⟩
                            exact ⟨q, false, c, tl, s, by rw [hrem_eq, hhd_eq, hqb_eq, hans_eq], hcv, htl_len, hs⟩
                        | false =>
                            right; right
                            have hite0 := evalProg_ite_of (f := (pb1.add pb0).eval (2 * M + 1) + 3 * M + 24) (t :=
                              okTlE)
                              hlet0 (by simpa [hchk0, hcv] using hfail) (by omega)
                            have hbiF := evalProg_ite_of (f := (pb1.add pb0).eval (2 * M + 1) + 4 * M + 36) (f' :=
                              failE)
                              hcmpF (by simpa [evalBinOp, wordToBool, hF] using hite0) (by omega)
                            have hbi := evalProg_ite_of (f := (pb1.add pb0).eval (2 * M + 1) + 5 * M + 48) (t := brT)
                              hcmpT (by simpa [evalBinOp, wordToBool, hT] using hbiF) (by omega)
                            refine ⟨⟨hnil, fun q' ans' c' tl' heq => ?_⟩, hclose hbi (by dsimp only [stepCost]; omega)⟩
                            have ⟨hh, _⟩ := pairWord_inj (hrem_eq.symm.trans heq)
                            have ⟨hqb', hc'⟩ := pairWord_inj (hhd_eq.symm.trans hh)
                            have ⟨hq', ha'⟩ := pairWord_inj (hqb_eq.symm.trans hqb')
                            rw [hans_eq] at ha'; cases ha'; subst hq'; subst hc'; exact hcv
                    | false =>
                        right; right
                        have hbiF := evalProg_ite_of (f := M + 18) (t := brF) hcmpF
                          (by simpa [evalBinOp, wordToBool, hF] using hfail) (by omega)
                        have hbi := evalProg_ite_of (f := 2 * M + 30) (t := brT) hcmpT
                          (by simpa [evalBinOp, wordToBool, hT] using hbiF) (by omega)
                        refine ⟨⟨hnil, fun q' ans' c' tl' heq => ?_⟩, hclose hbi (by dsimp only [stepCost]; omega)⟩
                        have ⟨hh, _⟩ := pairWord_inj (hrem_eq.symm.trans heq)
                        have ⟨hqb', _⟩ := pairWord_inj (hhd_eq.symm.trans hh)
                        have ⟨_, ha'⟩ := pairWord_inj (hqb_eq.symm.trans hqb')
                        cases ans' <;> simp [ha'] at hT hF

private theorem evalLoop_verifyCerts_total
    {q1 q0 : OracleProg} {pb1 pb0 : PolyBound} {C : Oracle} {Chk1 Chk0 : Lang}
    (h1 : DecidesInPoly q1 C pb1 Chk1) (h0 : DecidesInPoly q0 C pb0 Chk0)
    (M : Nat) (xs rem : Word) (env : List Word) (hrem : rem.length ≤ M) :
    let stepCost := (pb1.add pb0).eval (2 * M + 1) + 40 * M + 160
    ∃ rem' ok s, s ≤ xs.length * (stepCost + 1) ∧
      evalLoop (xs.length * (stepCost + 1)) xs (pairWord rem [true])
        (verifyCertsStep q1 q0) C env = some (pairWord rem' (if ok then [true] else []), s) ∧
      (rem' = [] ∧ ok = true →
        ∃ tbl : List (Word × Bool × Word), rem = encCertTable tbl ∧
          ∀ e ∈ tbl, (if e.2.1 then Chk1 else Chk0) (pairWord e.1 e.2.2) = true) ∧
      (∀ tbl : List (Word × Bool × Word), rem = encCertTable tbl → tbl.length ≤ xs.length →
        (∀ e ∈ tbl, (if e.2.1 then Chk1 else Chk0) (pairWord e.1 e.2.2) = true) →
        rem' = [] ∧ ok = true) := by
  intro stepCost
  have hsc : 120 ≤ stepCost := by dsimp only [stepCost]; omega
  induction xs generalizing rem with
  | nil =>
      refine ⟨rem, true, 0, by simp, by simp [evalLoop], ?_, ?_⟩
      · rintro ⟨rfl, _⟩; exact ⟨[], rfl, by simp⟩
      · intro tbl htbl hlen _; cases tbl with
        | nil => exact ⟨htbl, rfl⟩
        | cons _ _ => simp at hlen
  | cons bit bs ih =>
      rcases evalStep_verifyCerts h1 h0 M bit rem env hrem with
        ⟨rfl, s₁, hst⟩ | ⟨q, ans, c, tl, s₁, hreq, hchk, htlen, hst⟩ | ⟨⟨hnil, hbad⟩, s₁, hst⟩
      · rcases ih [] (by simp) with ⟨rem', ok, s₂, _, he₂, hsnd, hcmp⟩
        have hres := evalLoop_cons_of (f :=
          (bs.length + 1) * (stepCost + 1)) hst he₂ (by dsimp only [stepCost]; nlinarith)
        refine ⟨rem', ok, _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, hres, ?_, ?_⟩
        · intro hok; exact ⟨[], rfl, by simp⟩
        · intro tbl htbl _ _; cases tbl with
          | nil => exact hcmp [] rfl (by simp) (by simp)
          | cons _ _ => simp [encCertTable] at htbl
      · rcases ih tl (by omega) with ⟨rem', ok, s₂, _, he₂, hsnd, hcmp⟩
        have hres := evalLoop_cons_of (f :=
          (bs.length + 1) * (stepCost + 1)) hst he₂ (by dsimp only [stepCost]; nlinarith)
        refine ⟨rem', ok, _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres, hres, ?_, ?_⟩
        · intro hok; rcases hsnd hok with ⟨tbl, rfl, hvalid⟩
          refine ⟨(q, ans, c) :: tbl, hreq, fun e he => ?_⟩
          rcases List.mem_cons.mp he with rfl | hr
          · exact hchk
          · exact hvalid e hr
        · intro tbl htbl hlen hvalid; cases tbl with
          | nil => simp [encCertTable] at htbl; rw [htbl] at hreq; simp at hreq
          | cons hd rest =>
              rcases hd with ⟨q', ans', c'⟩
              have ⟨_, htl_eq⟩ := pairWord_inj (hreq.symm.trans htbl)
              exact hcmp rest htl_eq (by simp at hlen; omega) (fun e he => hvalid e (List.mem_cons_of_mem _ he))
      · rcases evalLoop_verifyCerts_false bs [] q1 q0 C env with ⟨s₂, _, he₂⟩
        have he₂' : evalLoop (bs.length * (stepCost + 1)) bs (pairWord [] [])
            (verifyCertsStep q1 q0) C env = some (pairWord (if bs = [] then [] else []) [], s₂) :=
          evalLoop_mono (by dsimp only [stepCost]; nlinarith) he₂
        have hres := evalLoop_cons_of (f :=
          (bs.length + 1) * (stepCost + 1)) hst he₂' (by dsimp only [stepCost]; nlinarith)
        refine ⟨if bs =
          [] then [] else [], false, _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
          by simpa using hres, ?_, ?_⟩
        · rintro ⟨_, h⟩; cases h
        · intro tbl htbl _ hvalid; cases tbl with
          | nil => exact False.elim (hnil htbl)
          | cons hd rest =>
              rcases hd with ⟨q', ans', c'⟩
              have h1' := hbad q' ans' c' (encCertTable rest) htbl
              have h2' := hvalid (q', ans', c') (List.mem_cons_self ..)
              rw [h1'] at h2'; cases h2'

/-- `verifyCertsProg q1 q0` runs in polynomial time under `C` and accepts `t` iff `t = encCertTable tbl`
for a certified table every entry of which satisfies `Chk1`/`Chk0`. -/
private theorem verifyCerts_inPOracle
    {q1 q0 : OracleProg} {pb1 pb0 : PolyBound} {C : Oracle} {Chk1 Chk0 : Lang}
    (h1 : DecidesInPoly q1 C pb1 Chk1) (h0 : DecidesInPoly q0 C pb0 Chk0) :
    ∃ (L : Lang), InPOracle C L ∧
      (∀ t, L t = true → ∃ tbl : List (Word × Bool × Word), t = encCertTable tbl ∧
        ∀ e ∈ tbl, (if e.2.1 then Chk1 else Chk0) (pairWord e.1 e.2.2) = true) ∧
      (∀ tbl : List (Word × Bool × Word),
        (∀ e ∈ tbl, (if e.2.1 then Chk1 else Chk0) (pairWord e.1 e.2.2) = true) →
        L (encCertTable tbl) = true) := by
  let pb2M : PolyBound := ⟨2, 1⟩
  let pbStep : PolyBound := ((pb1.add pb0).comp pb2M).add (PolyBound.linear 200)
  let pbTot : PolyBound := ((PolyBound.linear 2).mul pbStep).add (PolyBound.linear 10)
  have hrun : ∀ t : Word, ∃ res s, evalProg (pbTot.eval t.length) (verifyCertsProg q1 q0) C [t] = some (res, s) ∧
      (wordToBool res = true → ∃ tbl : List (Word × Bool × Word), t = encCertTable tbl ∧
        ∀ e ∈ tbl, (if e.2.1 then Chk1 else Chk0) (pairWord e.1 e.2.2) = true) ∧
      (∀ tbl : List (Word × Bool × Word), t = encCertTable tbl →
        (∀ e ∈ tbl, (if e.2.1 then Chk1 else Chk0) (pairWord e.1 e.2.2) = true) →
        wordToBool res = true) := by
    intro t
    have hv0 := evalProg_var_of (f := 1) (by omega) 0 C [t]
    have hinit := evalProg_binary_of (op := .pairW) (f := 2 * t.length + 10) hv0
      (evalProg_const_of (w := [true]) (f := 2) (by simp) C [t]) (by simp [binOpCost]; omega)
    rcases evalLoop_verifyCerts_total h1 h0 t.length t t [t] (le_refl _) with ⟨rem', ok, sL, _, hL, hsnd, hcmp⟩
    have hstep_le : (pb1.add pb0).eval (2 * t.length + 1) + 40 * t.length + 161 ≤ pbStep.eval t.length := by
      have h2m : 2 * t.length + 1 ≤ pb2M.eval t.length := by simp [pb2M, PolyBound.eval]; omega
      have hc := le_trans ((pb1.add pb0).eval_mono h2m) ((pb1.add pb0).le_comp pb2M t.length)
      have ha := ((pb1.add pb0).comp pb2M).le_add (PolyBound.linear 200) t.length
      simp only [PolyBound.eval_linear] at ha; dsimp only [pbStep]; omega
    have hL' : evalLoop (t.length * pbStep.eval t.length) t (pairWord t [true])
        (verifyCertsStep q1 q0) C [t] = some (pairWord rem' (if ok then [true] else []), sL) :=
      evalLoop_mono (by nlinarith) hL
    have hlb := evalProg_loopBits_of (f := (t.length + 1) * pbStep.eval t.length + 2 * t.length + 16)
      hv0 (by simpa [evalBinOp] using hinit) hL' (by nlinarith)
    let accW := pairWord rem' (if ok then [true] else [])
    have hrem'_le : rem'.length ≤ (t.length + 1) * pbStep.eval t.length + 3 * t.length + 16 := by
      have h1' := evalProg_length_le hlb
      have hs_lb := (evalProg_steps_le_fuel hlb).2
      simp only [maxEnv] at h1'
      have hlt : rem'.length < (pairWord rem' (if ok then [true] else [])).length := by
        rw [pairWord_length]; omega
      omega
    have heqNil := evalProg_binary_of (op := .eqWord) (f := rem'.length + 10)
      (evalProg_unary_of (op := .fstW) (f := 2) (evalProg_var_of (f := 1) (by omega) 0 C [accW, t]) (by omega))
      (evalProg_const_of (w := []) (f := 1) (by simp) C [accW, t]) (by simp [binOpCost])
    have hsndW := evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 C [accW, t]) (by omega)
    have hnilW := evalProg_const_of (w := []) (f := 1) (by simp) C [accW, t]
    have htot_ge : 2 * ((t.length + 1) * pbStep.eval t.length) + 5 * t.length + 50 ≤ pbTot.eval t.length := by
      have hm := (PolyBound.linear 2).le_mul pbStep t.length
      have ha := ((PolyBound.linear 2).mul pbStep).le_add (PolyBound.linear 10) t.length
      simp only [PolyBound.eval_linear] at hm ha; dsimp only [pbTot]; nlinarith
    cases hrz : (rem' == []) with
    | true =>
        have hrem_nil : rem' = [] := eq_of_beq hrz
        have hite := evalProg_ite_of (f := rem'.length + 16) (f' := .const []) heqNil
          (by simpa [evalUnaryOp, evalBinOp, accW, wordToBool, hrz] using hsndW) (by omega)
        have hlet := evalProg_letE_of (f := pbTot.eval t.length) hlb hite (by omega)
        refine ⟨if ok then [true] else [], _, by simpa [verifyCertsProg, evalUnaryOp, accW] using hlet, ?_, ?_⟩
        · intro hwb; have hok : ok = true := by cases ok <;> simp [wordToBool] at hwb ⊢
          exact hsnd ⟨hrem_nil, hok⟩
        · intro tbl htbl hvalid
          have htlen : tbl.length ≤ t.length := by
            have := list_length_le_encodeWordList (tbl.map fun e => pairWord (pairWord e.1 [e.2.1]) e.2.2)
            simpa [htbl, encCertTable] using this
          have ⟨_, hok⟩ := hcmp tbl htbl htlen hvalid
          simp [hok, wordToBool]
    | false =>
        have hite := evalProg_ite_of (f := rem'.length + 16) (t := .sndE (.var 0)) heqNil
          (by simpa [evalUnaryOp, evalBinOp, accW, wordToBool, hrz] using hnilW) (by omega)
        have hlet := evalProg_letE_of (f := pbTot.eval t.length) hlb hite (by omega)
        refine ⟨[], _, by simpa [verifyCertsProg] using hlet, ?_, ?_⟩
        · intro hwb; simp [wordToBool] at hwb
        · intro tbl htbl hvalid
          have htlen : tbl.length ≤ t.length := by
            have := list_length_le_encodeWordList (tbl.map fun e => pairWord (pairWord e.1 [e.2.1]) e.2.2)
            simpa [htbl, encCertTable] using this
          have ⟨hr0, _⟩ := hcmp tbl htbl htlen hvalid
          simp [hr0] at hrz
  refine ⟨fun t => match evalProg (pbTot.eval t.length) (verifyCertsProg q1 q0) C [t] with
      | some (v, _) => wordToBool v | none => false,
    ⟨verifyCertsProg q1 q0, pbTot, fun t => ?_⟩, fun t ht => ?_, fun tbl hvalid => ?_⟩
  · rcases hrun t with ⟨res, s, he, _, _⟩; exact ⟨res, s, he, by dsimp only; rw [he]⟩
  · rcases hrun t with ⟨res, s, he, hsnd, _⟩; dsimp only at ht; rw [he] at ht; exact hsnd ht
  · rcases hrun (encCertTable tbl) with ⟨res, s, he, _, hcmp⟩; dsimp only; rw [he]; exact hcmp tbl rfl hvalid

/-- Bit length of an `encodeWordList` whose elements all have length at most `L`. -/
theorem encodeWordList_length_le_mul (ws : List Word) (L : Nat)
    (hL : ∀ w ∈ ws, w.length ≤ L) :
    (encodeWordList ws).length ≤ ws.length * (2 * L + 1) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w rest ih =>
      have hw : w.length ≤ L := hL w (List.mem_cons_self ..)
      have hr := ih (fun u hu => hL u (List.mem_cons_of_mem _ hu))
      simp only [encodeWordList, pairWord_length, List.length_cons]
      nlinarith

/-- Helper extracting `evalProg` acceptance of a clocked `simClockProg` simulation that returns
`true :: v` with `wordToBool v = true`. -/
private theorem simClock_accept_inP (p : OracleProg) (pbClock : PolyBound) :
    InP (fun z => match evalProg (pbClock.eval z.length) p emptyOracle [z] with
      | some (true :: v, _) => wordToBool v | _ => false) := by
  rcases simClockProg_poly p pbClock with ⟨pbTot, hsim⟩
  let q : OracleProg :=
    .letE (simClockProg p pbClock)
      (.ite (.var 0)
        (.ite (.unary .tailW (.var 0))
          (.unary .tailW (.unary .tailW (.var 0)))
          (.const []))
        (.const []))
  refine ⟨q, pbTot.add (PolyBound.const 20),
    ⟨simClockProg_oracleFree p pbClock, trivial, ⟨trivial, trivial, trivial⟩, trivial⟩, fun z => ?_⟩
  rcases hsim emptyOracle z with ⟨s, hs⟩
  have hle := pbTot.le_add (PolyBound.const 20) z.length
  simp only [PolyBound.eval_const] at hle
  cases he : evalProg (pbClock.eval z.length) p emptyOracle [z] with
  | none =>
      rw [he] at hs; dsimp only at hs
      have hite := evalProg_ite_of (f := 6) (t :=
        .ite (.unary .tailW (.var 0)) (.unary .tailW (.unary .tailW (.var 0))) (.const []))
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [[], z])
        (by simpa [wordToBool] using evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle [[], z]) (by omega)
      have hlet := evalProg_letE_of (f := (pbTot.add (PolyBound.const 20)).eval z.length) hs hite (by omega)
      exact ⟨[], _, by simpa [q] using hlet, by simp [wordToBool, he]⟩
  | some pr =>
      rcases pr with ⟨out, _⟩; rw [he] at hs; dsimp only at hs
      cases out with
      | nil =>
          have ht : evalProg 2 (.unary .tailW (.var 0)) emptyOracle [[true], z] = some ([], 2) := by
            simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [[true], z]) (by omega)
          have hi2 := evalProg_ite_of (f := 6) (t := .unary .tailW (.unary .tailW (.var 0))) ht
            (by simpa [wordToBool] using evalProg_const_of (w := []) (f :=
              1) (by simp) emptyOracle [[true], z]) (by omega)
          have hi1 := evalProg_ite_of (f := 10) (f' := .const [])
            (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [[true], z]) (by simpa [wordToBool] using hi2) (by omega)
          have hlet := evalProg_letE_of (f := (pbTot.add (PolyBound.const 20)).eval z.length) hs hi1 (by omega)
          exact ⟨[], _, by simpa [q] using hlet, by simp [wordToBool, he]⟩
      | cons b v =>
          have ht : evalProg 2 (.unary .tailW (.var 0)) emptyOracle [true :: b :: v, z] = some (b :: v, 2) := by
            simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 2)
              (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [true :: b :: v, z]) (by omega)
          cases b with
          | false =>
              have hi2 := evalProg_ite_of (f := 6) (t := .unary .tailW (.unary .tailW (.var 0))) ht
                (by simpa [wordToBool] using evalProg_const_of (w := []) (f :=
                  1) (by simp) emptyOracle [true :: false :: v, z]) (by omega)
              have hi1 := evalProg_ite_of (f := 10) (f' := .const [])
                (evalProg_var_of (f :=
                  1) (by omega) 0 emptyOracle [true :: false :: v, z]) (by simpa [wordToBool] using hi2) (by omega)
              have hlet := evalProg_letE_of (f := (pbTot.add (PolyBound.const 20)).eval z.length) hs hi1 (by omega)
              exact ⟨[], _, by simpa [q] using hlet, by simp [wordToBool, he]⟩
          | true =>
              have htt : evalProg 3 (.unary .tailW (.unary .tailW (.var 0))) emptyOracle [true :: true :: v, z] =
                some (v, 3) := by
                simpa [evalUnaryOp] using evalProg_unary_of (op := .tailW) (f := 3) ht (by omega)
              have hi2 := evalProg_ite_of (f := 8) (f' := .const []) ht (by simpa [wordToBool] using htt) (by omega)
              have hi1 := evalProg_ite_of (f := 12) (f' := .const [])
                (evalProg_var_of (f :=
                  1) (by omega) 0 emptyOracle [true :: true :: v, z]) (by simpa [wordToBool] using hi2) (by omega)
              have hlet := evalProg_letE_of (f := (pbTot.add (PolyBound.const 20)).eval z.length) hs hi1 (by omega)
              exact ⟨v, _, by simpa [q] using hlet, by simp [he]⟩

/-- `collectQueries` of a `MaxVar k` program ignores environment entries at indices `≥ k`. -/
private theorem collectQueries_env_append :
    ∀ (f k : Nat) (p : OracleProg) (B : Oracle) (env₁ env₂ : List Word),
      MaxVar k p → env₁.length = k →
      collectQueries f p B (env₁ ++ env₂) = collectQueries f p B env₁ := by
  suffices h : ∀ n : Nat,
      (∀ f, f ≤ n → ∀ k p B env₁ env₂, MaxVar k p → env₁.length = k →
        collectQueries f p B (env₁ ++ env₂) = collectQueries f p B env₁) ∧
      (∀ f, f ≤ n → ∀ k xs acc step B env₁ env₂, MaxVar (k + 2) step → env₁.length = k →
        collectLoopQueries f xs acc step B (env₁ ++ env₂) = collectLoopQueries f xs acc step B env₁) by
    intro f; exact (h f).1 f (le_refl _)
  intro n; induction n with
  | zero =>
      refine ⟨fun f hf _ _ _ _ _ _ _ => ?_, fun f hf _ xs _ _ _ _ _ _ _ => ?_⟩
      · have h0 : f = 0 := by omega
        subst h0; simp [collectQueries]
      · have h0 : f = 0 := by omega
        subst h0; cases xs <;> simp [collectLoopQueries]
  | succ n ih =>
      have hloop : ∀ f, f ≤ n + 1 → ∀ k xs acc step B env₁ env₂,
          MaxVar (k + 2) step → env₁.length = k →
          collectLoopQueries f xs acc step B (env₁ ++ env₂) = collectLoopQueries f xs acc step B env₁ := by
        intro f hf k xs acc step B env₁ env₂ hmv hlen
        cases xs with
        | nil => simp [collectLoopQueries]
        | cons b bs =>
            cases f with
            | zero => simp [collectLoopQueries]
            | succ g =>
                simp only [collectLoopQueries]
                have he := evalProg_env_append g (k + 2) step B ([b] :: acc :: env₁) env₂ hmv (by simp [hlen])
                have hc := ih.1 g (by omega) (k + 2) step B ([b] :: acc :: env₁) env₂ hmv (by simp [hlen])
                simp only [List.cons_append] at he hc; rw [he, hc]
                cases evalProg g step B ([b] :: acc :: env₁) with
                | none => rfl
                | some p1 =>
                    rcases p1 with ⟨acc', s₁⟩; dsimp only
                    rw [ih.2 (g - s₁) (by omega) k bs acc' step B env₁ env₂ hmv hlen]
      refine ⟨fun f hf k p B env₁ env₂ hmv hlen => ?_, hloop⟩
      cases f with
      | zero => simp [collectQueries]
      | succ g =>
          cases p with
          | var _ | const _ => simp [collectQueries]
          | unary _ e => simp only [collectQueries]; exact ih.1 g (by omega) k e B env₁ env₂ hmv hlen
          | binary _ e₁ e₂ =>
              simp only [collectQueries]
              rw [evalProg_env_append g k e₁ B env₁ env₂ hmv.1 hlen,
                ih.1 g (by omega) k e₁ B env₁ env₂ hmv.1 hlen]
              cases evalProg g e₁ B env₁ with
              | none => rfl
              | some p1 => rcases p1 with ⟨_, s₁⟩; dsimp only; rw [ih.1 (g - s₁) (by omega) k e₂ B env₁ env₂ hmv.2 hlen]
          | ite c t f' =>
              simp only [collectQueries]
              rw [evalProg_env_append g k c B env₁ env₂ hmv.1 hlen,
                ih.1 g (by omega) k c B env₁ env₂ hmv.1 hlen]
              cases evalProg g c B env₁ with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨vc, s₁⟩; dsimp only
                  cases wordToBool vc <;> simp only [↓reduceIte, Bool.false_eq_true]
                  · rw [ih.1 (g - s₁) (by omega) k f' B env₁ env₂ hmv.2.2 hlen]
                  · rw [ih.1 (g - s₁) (by omega) k t B env₁ env₂ hmv.2.1 hlen]
          | letE e body =>
              simp only [collectQueries]
              rw [evalProg_env_append g k e B env₁ env₂ hmv.1 hlen,
                ih.1 g (by omega) k e B env₁ env₂ hmv.1 hlen]
              cases evalProg g e B env₁ with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨ve, s₁⟩; dsimp only
                  have hb := ih.1 (g - s₁) (by omega) (k + 1) body B (ve :: env₁) env₂ hmv.2 (by simp [hlen])
                  simp only [List.cons_append] at hb; rw [hb]
          | loopBits xs init step =>
              simp only [collectQueries]
              rw [evalProg_env_append g k xs B env₁ env₂ hmv.1 hlen,
                ih.1 g (by omega) k xs B env₁ env₂ hmv.1 hlen]
              cases evalProg g xs B env₁ with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨vxs, s₁⟩; dsimp only
                  rw [evalProg_env_append (g - s₁) k init B env₁ env₂ hmv.2.1 hlen,
                    ih.1 (g - s₁) (by omega) k init B env₁ env₂ hmv.2.1 hlen]
                  cases evalProg (g - s₁) init B env₁ with
                  | none => rfl
                  | some p2 =>
                      rcases p2 with ⟨vinit, s₂⟩; dsimp only
                      rw [ih.2 (g - s₁ - s₂) (by omega) k vxs vinit step B env₁ env₂ hmv.2.2 hlen]
          | oracleQuery q =>
              simp only [collectQueries]
              rw [evalProg_env_append g k q B env₁ env₂ hmv hlen,
                ih.1 g (by omega) k q B env₁ env₂ hmv hlen]
          | simProg c a b =>
              simp only [collectQueries]
              rw [evalProg_env_append g k c B env₁ env₂ hmv.1 hlen,
                ih.1 g (by omega) k c B env₁ env₂ hmv.1 hlen]
              cases evalProg g c B env₁ with
              | none => rfl
              | some p1 =>
                  rcases p1 with ⟨_, s₁⟩; dsimp only
                  rw [evalProg_env_append (g - s₁) k a B env₁ env₂ hmv.2.1 hlen,
                    ih.1 (g - s₁) (by omega) k a B env₁ env₂ hmv.2.1 hlen]
                  cases evalProg (g - s₁) a B env₁ with
                  | none => rfl
                  | some p2 =>
                      rcases p2 with ⟨_, s₂⟩; dsimp only
                      rw [ih.1 (g - s₁ - s₂) (by omega) k b B env₁ env₂ hmv.2.2 hlen]

/-- Bit length of an `encCertTable` whose entries all satisfy `4 * |q| + |c| + 10 ≤ L`. -/
private theorem encCertTable_length_le (tbl : List (Word × Bool × Word)) (L : Nat)
    (hL : ∀ e ∈ tbl, 4 * e.1.length + e.2.2.length + 10 ≤ L) :
    (encCertTable tbl).length ≤ tbl.length * (2 * L + 1) := by
  have h1 := encodeWordList_length_le_mul (tbl.map fun e => pairWord (pairWord e.1 [e.2.1]) e.2.2) L (by
    intro w hw; rcases List.mem_map.mp hw with ⟨e, he, rfl⟩
    have := hL e he; simp only [pairWord_length, List.length_singleton]; omega)
  simpa [encCertTable, List.length_map] using h1

/-- Standalone arithmetic bound for the clocked table-substitution budget in `inNPOracle_trans_of_sn`. -/
private theorem subst_clock_bound (pbTA : PolyBound) (zLen tLen sA : Nat)
    (ht : tLen ≤ zLen) (hs : sA ≤ pbTA.eval zLen) :
    sA * ((tLen + 2) * (10 * tLen + 2 * (zLen + pbTA.eval zLen) + 80) + 200) + 20 ≤
      (PolyBound.mk (16 * pbTA.c * pbTA.c + 800 * pbTA.c + 500) (2 * pbTA.d + 2)).eval zLen := by
  set m := zLen + 1
  have hm1 : 1 ≤ m := by omega
  have hpow1 : 1 ≤ m ^ pbTA.d := Nat.one_le_pow _ _ hm1
  have hpow_ge : m ^ pbTA.d ≤ m ^ (pbTA.d + 1) := Nat.pow_le_pow_right hm1 (by omega)
  have hm_le : m ≤ m ^ (pbTA.d + 1) := by
    calc m = m ^ 1 := (Nat.pow_one m).symm
      _ ≤ m ^ (pbTA.d + 1) := Nat.pow_le_pow_right hm1 (by omega)
  have hpb : pbTA.eval zLen = pbTA.c * m ^ pbTA.d + pbTA.c := by simp [PolyBound.eval, m]
  have hpb_le : pbTA.eval zLen ≤ 2 * pbTA.c * m ^ (pbTA.d + 1) := by rw [hpb]; nlinarith
  have hpow_ge0 : 1 ≤ m ^ (pbTA.d + 1) := Nat.one_le_pow _ _ hm1
  have hfac1 : 10 * tLen + 2 * (zLen + pbTA.eval zLen) + 80 ≤
      (4 * pbTA.c + 100) * m ^ (pbTA.d + 1) := by
    have : 10 * tLen + 2 * zLen + 80 ≤ 100 * m ^ (pbTA.d + 1) := by
      have hm_eq : zLen ≤ m := by omega
      omega
    nlinarith
  have hfac2 : (tLen + 2) * (10 * tLen + 2 * (zLen + pbTA.eval zLen) + 80) + 200 ≤
      (8 * pbTA.c + 400) * m ^ (pbTA.d + 2) := by
    have ht2 : tLen + 2 ≤ 2 * m := by omega
    have hmul := Nat.mul_le_mul ht2 hfac1
    have hpow2 : 1 ≤ m ^ (pbTA.d + 2) := Nat.one_le_pow _ _ hm1
    have hmul_eq : 2 * m * ((4 * pbTA.c + 100) * m ^ (pbTA.d + 1)) =
        (8 * pbTA.c + 200) * m ^ (pbTA.d + 2) := by rw [Nat.pow_succ]; ring
    rw [hmul_eq] at hmul; nlinarith
  have hs_le' : sA ≤ (2 * pbTA.c) * m ^ pbTA.d := by rw [hpb] at hs; nlinarith
  have hmul2 := Nat.mul_le_mul hs_le' hfac2
  have hpow_tot : m ^ pbTA.d * m ^ (pbTA.d + 2) = m ^ (2 * pbTA.d + 2) := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpow_ge1 : 1 ≤ m ^ (2 * pbTA.d + 2) := Nat.one_le_pow _ _ hm1
  have hmul_eq2 : 2 * pbTA.c * m ^ pbTA.d * ((8 * pbTA.c + 400) * m ^ (pbTA.d + 2)) =
      (16 * pbTA.c * pbTA.c + 800 * pbTA.c) * m ^ (2 * pbTA.d + 2) := by
    calc 2 * pbTA.c * m ^ pbTA.d * ((8 * pbTA.c + 400) * m ^ (pbTA.d + 2))
        = (16 * pbTA.c * pbTA.c + 800 * pbTA.c) * (m ^ pbTA.d * m ^ (pbTA.d + 2)) := by ring
      _ = (16 * pbTA.c * pbTA.c + 800 * pbTA.c) * m ^ (2 * pbTA.d + 2) := by rw [hpow_tot]
  rw [hmul_eq2] at hmul2
  show _ ≤ (16 * pbTA.c * pbTA.c + 800 * pbTA.c + 500) * m ^ (2 * pbTA.d + 2) +
      (16 * pbTA.c * pbTA.c + 800 * pbTA.c + 500)
  nlinarith

/-- Core Long (1982) oracle-elimination lemma: if `A ∈ NP^B` and `B ∈ NP^C ∩ co-NP^C`, then
`A ∈ NP^C` via certified query-table guessing and oracle-free table substitution. -/
theorem inNPOracle_trans_of_sn {A B C : Lang}
    (hA : InNPOracle B A) (hB1 : InNPOracle C B) (hB0 : InCoNPOracle C B) :
    InNPOracle C A := by
  rcases hA with ⟨VA, pA, pbTA, pbWA, hdecA, hiffA⟩
  rcases hB1 with ⟨V1, p1, pbT1, pbW1, hdec1, hiff1⟩
  rcases hB0 with ⟨V0, p0, pbT0, pbW0, hdec0, hiff0⟩
  let Chk1 : Lang := fun z => decide ((sndWord z).length ≤ pbW1.eval (fstWord z).length) && V1 z
  let Chk0 : Lang := fun z => decide ((sndWord z).length ≤ pbW0.eval (fstWord z).length) && V0 z
  have hChk1 : InPOracle C Chk1 :=
    inPOracle_and (inP_subset_inPOracle (inP_snd_length_le_polyBound pbW1) C) ⟨p1, pbT1, hdec1⟩
  have hChk0 : InPOracle C Chk0 :=
    inPOracle_and (inP_subset_inPOracle (inP_snd_length_le_polyBound pbW0) C) ⟨p0, pbT0, hdec0⟩
  rcases hChk1 with ⟨q1, pb1, hq1⟩
  rcases hChk0 with ⟨q0, pb0, hq0⟩
  rcases verifyCerts_inPOracle hq1 hq0 with ⟨Lcert, hLcert, hCertSound, hCertComp⟩
  let progSub : OracleProg :=
    .letE (.sndE (.var 0)) (.letE (.fstE (.var 1)) (substOracleTable 1 (clampVars 1 pA)))
  let pbClock : PolyBound := ⟨16 * pbTA.c * pbTA.c + 800 * pbTA.c + 500, 2 * pbTA.d + 2⟩
  let Lsim : Lang := fun z =>
    match evalProg (pbClock.eval z.length) progSub emptyOracle [z] with
    | some (true :: v, _) => wordToBool v | _ => false
  have hLsim : InP Lsim := simClock_accept_inP progSub pbClock
  let VC : Lang := fun u =>
    (decide ((fstWord (sndWord u)).length ≤ pbWA.eval (fstWord u).length) &&
      Lcert (sndWord (sndWord u))) &&
      Lsim (pairWord (pairWord (fstWord u) (fstWord (sndWord u))) (sndWord (sndWord u)))
  have hVC : InPOracle C VC := by
    have hLen : InP (fun u => decide ((fstWord (sndWord u)).length ≤ pbWA.eval (fstWord u).length)) := by
      have h0 := inP_comp_polyFn (inP_snd_length_le_polyBound pbWA)
        (polyFn_pair polyFn_fst (polyFn_comp polyFn_fst polyFn_snd))
      simpa using h0
    have hC1 : InPOracle C (fun u => Lcert (sndWord (sndWord u))) :=
      inPOracle_comp_polyFn hLcert (polyFn_comp polyFn_snd polyFn_snd)
    have hS1 : InPOracle C (fun u => Lsim (pairWord (pairWord (fstWord u) (fstWord (sndWord u))) (sndWord
      (sndWord u)))) :=
      inP_subset_inPOracle (inP_comp_polyFn hLsim
        (polyFn_pair (polyFn_pair polyFn_fst (polyFn_comp polyFn_fst polyFn_snd))
          (polyFn_comp polyFn_snd polyFn_snd))) C
    exact inPOracle_and (inPOracle_and (inP_subset_inPOracle hLen C) hC1) hS1
  -- Build a polynomial witness bound pbWC for wC = pairWord wA (encCertTable tbl).
  let pbZ : PolyBound := (PolyBound.linear 2).add pbWA
  let pbS : PolyBound := pbTA.comp pbZ
  let pbQ : PolyBound := pbZ.add pbS
  let pbW10 : PolyBound := pbW1.add pbW0
  let pbEntry : PolyBound := ((PolyBound.linear 10).comp pbQ).add (pbW10.comp pbQ)
  let pbTbl : PolyBound := pbS.mul ((PolyBound.linear 3).comp pbEntry)
  let pbWC : PolyBound := ((PolyBound.linear 3).comp pbWA).add pbTbl
  rcases hVC with ⟨pC, pbTC, hdecC⟩
  refine ⟨VC, pC, pbTC, pbWC, hdecC, fun x => ⟨?_, ?_⟩⟩
  · intro hAx
    rcases (hiffA x).mp hAx with ⟨wA, hwA, hVA⟩
    rcases hdecA (pairWord x wA) with ⟨vA, sA, heA, hvbA⟩
    have hwbA : wordToBool vA = true := by rw [hvbA, hVA]
    have hsA_le : sA ≤ pbTA.eval (pairWord x wA).length := (evalProg_steps_le_fuel heA).2
    have heA_c : evalProg (pbTA.eval (pairWord x wA).length) (clampVars 1 pA) B [pairWord x wA] = some (vA, sA) := by
      rw [evalProg_clampVars _ 1 pA B [pairWord x wA] (by simp)]; exact heA
    let qs := collectQueries (pbTA.eval (pairWord x wA).length) (clampVars 1 pA) B [pairWord x wA]
    have hqb := collectQueries_bounds _ (clampVars 1 pA) B [pairWord x wA] vA sA heA_c
    have hcertEx : ∀ q : Word, ∃ c : Word, c.length ≤ pbW10.eval q.length ∧
        (if B q then Chk1 else Chk0) (pairWord q c) = true := by
      intro q; cases hBq : B q with
      | true =>
          rcases (hiff1 q).mp hBq with ⟨c, hc, hv1⟩
          have ha := pbW1.le_add pbW0 q.length
          refine ⟨c, by dsimp only [pbW10]; omega, ?_⟩
          simp [Chk1, hc, hv1]
      | false =>
          have hBc : compLang B q = true := by simp [compLang, hBq]
          rcases (hiff0 q).mp hBc with ⟨c, hc, hv0⟩
          have ha := pbW1.le_add pbW0 q.length
          refine ⟨c, by dsimp only [pbW10]; omega, ?_⟩
          simp [Chk0, hc, hv0]
    let certOf : Word → Word := fun q => Classical.choose (hcertEx q)
    have hcertSpec : ∀ q, (certOf q).length ≤ pbW10.eval q.length ∧
        (if B q then Chk1 else Chk0) (pairWord q (certOf q)) = true :=
      fun q => Classical.choose_spec (hcertEx q)
    let tbl : List (Word × Bool × Word) := qs.map fun q => (q, B q, certOf q)
    let t := encCertTable tbl
    let wC := pairWord wA t
    have hz_le : (pairWord x wA).length ≤ pbZ.eval x.length := by
      have ha := (PolyBound.linear 2).le_add pbWA x.length
      simp only [PolyBound.eval_linear, pairWord_length] at ha ⊢; dsimp only [pbZ]; omega
    have hs_le : sA ≤ pbS.eval x.length :=
      le_trans hsA_le (le_trans (pbTA.eval_mono hz_le) (pbTA.le_comp pbZ x.length))
    have hq_le : ∀ q ∈ qs, q.length ≤ pbQ.eval x.length := by
      intro q hq
      have h1' := hqb.2 q hq; simp only [maxEnv] at h1'
      have ha := pbZ.le_add pbS x.length; dsimp only [pbQ]; omega
    have hentry_le : ∀ e ∈ tbl, 4 * e.1.length + e.2.2.length + 10 ≤ pbEntry.eval x.length := by
      intro e he
      rcases List.mem_map.mp he with ⟨q, hq, rfl⟩
      have hql := hq_le q hq
      have hcl : (certOf q).length ≤ (pbW10.comp pbQ).eval x.length :=
        le_trans (hcertSpec q).1 (le_trans (pbW10.eval_mono hql) (pbW10.le_comp pbQ x.length))
      have h10 : 4 * q.length + 10 ≤ ((PolyBound.linear 10).comp pbQ).eval x.length := by
        have h1' := (PolyBound.linear 10).le_comp pbQ x.length
        simp only [PolyBound.eval_linear] at h1'; omega
      exact le_trans (by omega : 4 * q.length + (certOf q).length + 10 ≤
          (4 * q.length + 10) + (certOf q).length)
        (le_trans (Nat.add_le_add h10 hcl)
          (((PolyBound.linear 10).comp pbQ).le_add (pbW10.comp pbQ) x.length))
    have ht_le : t.length ≤ pbTbl.eval x.length := by
      have h1' := encCertTable_length_le tbl (pbEntry.eval x.length) hentry_le
      have hlen_t : tbl.length ≤ pbS.eval x.length := by
        simp only [tbl, List.length_map]; exact le_trans hqb.1 hs_le
      have h3 : 2 * pbEntry.eval x.length + 1 ≤ ((PolyBound.linear 3).comp pbEntry).eval x.length := by
        have hc := (PolyBound.linear 3).le_comp pbEntry x.length
        simp only [PolyBound.eval_linear] at hc; omega
      have hm := pbS.le_mul ((PolyBound.linear 3).comp pbEntry) x.length
      exact le_trans h1' (le_trans (Nat.mul_le_mul hlen_t h3) hm)
    have hwC_le : wC.length ≤ pbWC.eval x.length := by
      have h3 : 2 * wA.length + 1 ≤ ((PolyBound.linear 3).comp pbWA).eval x.length := by
        have hc := (PolyBound.linear 3).le_comp pbWA x.length
        simp only [PolyBound.eval_linear] at hc; omega
      have ha := ((PolyBound.linear 3).comp pbWA).le_add pbTbl x.length
      have hlen_w : wC.length = (2 * wA.length + 1) + t.length := by
        dsimp only [wC]; rw [pairWord_length]; omega
      rw [hlen_w]; exact le_trans (Nat.add_le_add h3 ht_le) ha
    have hLcert_t : Lcert t = true := hCertComp tbl fun e he => by
      rcases List.mem_map.mp he with ⟨q', _, rfl⟩; exact (hcertSpec q').2
    -- Completeness of substOracleTable inside progSub
    let z := pairWord (pairWord x wA) t
    have hz_len1 : (pairWord x wA).length ≤ z.length := by simp [z, pairWord_length]; omega
    have hz_len2 : t.length ≤ z.length := by simp [z, pairWord_length]; omega
    have heA_clamp : evalProg (pbTA.eval (pairWord x wA).length) (clampVars 1 pA) B ([pairWord x wA] ++ [z]) =
        some (vA, sA) := by
      rw [List.singleton_append, evalProg_clamp1_cons]; exact heA
    have hqs_eq : collectQueries (pbTA.eval (pairWord x wA).length) (clampVars 1 pA) B ([pairWord x wA] ++ [z]) = qs :=
      collectQueries_env_append _ 1 (clampVars 1 pA) B [pairWord x wA] [z] (clampVars_maxVar 1 pA) rfl
    have hmax : maxEnv ([pairWord x wA] ++ [z]) + sA ≤ z.length + pbTA.eval z.length := by
      have hm1 : maxEnv ([pairWord x wA] ++ [z]) ≤ z.length := by
        simp only [List.singleton_append, maxEnv]; omega
      have hs1 : sA ≤ pbTA.eval z.length := le_trans hsA_le (pbTA.eval_mono hz_len1)
      omega
    rcases evalProg_substOracleTable_complete B tbl (z.length + pbTA.eval z.length)
        (pbTA.eval (pairWord x wA).length) 1 (clampVars 1 pA) [pairWord x wA] [z] vA sA
        rfl heA_clamp hmax (fun q hq => by rw [hqs_eq] at hq; exact certTableLookup_map_mem B certOf qs hq)
      with ⟨sSub, _, hSub⟩
    have hK_le : sA * ((t.length + 2) * (10 * t.length + 2 * (z.length + pbTA.eval z.length) + 80) + 200) + 20 ≤
        pbClock.eval z.length :=
      subst_clock_bound pbTA z.length t.length sA hz_len2 (le_trans hsA_le (pbTA.eval_mono hz_len1))
    have hfst1 : evalProg 2 (.fstE (.var 1)) emptyOracle [t, z] = some (pairWord x wA, 2) := by
      simpa [z, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 1 emptyOracle [t, z]) (by omega)
    have hsnd0 : evalProg 2 (.sndE (.var 0)) emptyOracle [z] = some (t, 2) := by
      simpa [z, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)
    have hSub' : evalProg (sA * ((t.length + 2) * (10 * t.length + 2 * (z.length + pbTA.eval z.length) + 80) + 200))
        (substOracleTable 1 (clampVars 1 pA)) emptyOracle [pairWord x wA, t, z] = some (true :: vA, sSub) := by
      simpa [t] using hSub
    have hlet2 := evalProg_letE_of (f := pbClock.eval z.length - 6) hfst1 hSub' (by omega)
    have hlet1 := evalProg_letE_of (f := pbClock.eval z.length) hsnd0 hlet2 (by omega)
    have hLsim_z : Lsim z = true := by
      dsimp only [Lsim]
      have hsub_eq : ∃ s, evalProg (pbClock.eval z.length) progSub emptyOracle [z] = some (true :: vA, s) := ⟨_, hlet1⟩
      rcases hsub_eq with ⟨_, hsub_eq⟩; rw [hsub_eq]; exact hwbA
    refine ⟨wC, hwC_le, ?_⟩
    simp only [VC, wC, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨hwA, hLcert_t⟩, hLsim_z⟩
  · rintro ⟨wC, _, hVC_t⟩
    simp only [VC, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hVC_t
    rcases hVC_t with ⟨⟨hwA, hcert⟩, hsim⟩
    rcases hCertSound (sndWord wC) hcert with ⟨tbl, htbl_eq, htbl_val⟩
    have htbl_agree : ∀ q b, certTableLookup q tbl = some b → B q = b := by
      intro q b hlk
      have hmem : ∀ l : List (Word × Bool × Word), certTableLookup q l = some b →
          ∃ c, (q, b, c) ∈ l := by
        intro l; induction l with
        | nil => simp [certTableLookup]
        | cons hd rest ih =>
            rcases hd with ⟨q', b', c'⟩; simp only [certTableLookup]
            cases hcmp : (q' == q) with
            | true =>
                intro heq; simp only [↓reduceIte, Option.some.injEq] at heq
                subst heq; have := eq_of_beq hcmp; subst this; exact ⟨c', List.mem_cons_self ..⟩
            | false =>
                intro heq; rcases ih heq with ⟨c, hc⟩; exact ⟨c, List.mem_cons_of_mem _ hc⟩
      rcases hmem tbl hlk with ⟨c, hc⟩
      have hv := htbl_val (q, b, c) hc
      cases b with
      | true =>
          simp only [↓reduceIte, Chk1, Bool.and_eq_true, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord] at hv
          exact (hiff1 q).mpr ⟨c, hv.1, hv.2⟩
      | false =>
          simp only [↓reduceIte, Bool.false_eq_true, Chk0, Bool.and_eq_true, decide_eq_true_eq,
            fstWord_pairWord, sndWord_pairWord] at hv
          have hBc := (hiff0 q).mpr ⟨c, hv.1, hv.2⟩; simpa [compLang] using hBc
    dsimp only [Lsim] at hsim
    cases hsub : evalProg (pbClock.eval (pairWord (pairWord x (fstWord wC)) (sndWord wC)).length)
        progSub emptyOracle [pairWord (pairWord x (fstWord wC)) (sndWord wC)] with
    | none => rw [hsub] at hsim; simp at hsim
    | some pr =>
        rcases pr with ⟨out, sOut⟩; rw [hsub] at hsim
        cases out with
        | nil => simp at hsim
        | cons b v =>
            cases b with
            | false => simp at hsim
            | true =>
                dsimp only at hsim
                let z0 := pairWord (pairWord x (fstWord wC)) (sndWord wC)
                have hsub' : evalProg (pbClock.eval z0.length) progSub emptyOracle [z0] = some (true :: v, sOut) := hsub
                cases hf0 : pbClock.eval z0.length with
                | zero => rw [hf0] at hsub'; simp [progSub, evalProg] at hsub'
                | succ g0 =>
                    rw [hf0] at hsub'; simp only [progSub, evalProg] at hsub'
                    split at hsub' <;> [simp at hsub'; split at hsub' <;> [simp at hsub'; skip]]
                    rename_i _ vt st ht _ vr sr hr
                    simp only [Option.some.injEq, Prod.mk.injEq] at hsub'; rcases hsub' with ⟨rfl, _⟩
                    have htdet : evalProg 2 (.sndE (.var 0)) emptyOracle [z0] = some (sndWord wC, 2) := by
                      simpa [z0, evalUnaryOp] using evalProg_unary_of (op := .sndW) (f := 2)
                        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z0]) (by omega)
                    have hteq : vt = sndWord wC := (evalProg_det ht htdet).1; subst vt
                    cases hg1 : g0 - st with
                    | zero => rw [hg1] at hr; simp [evalProg] at hr
                    | succ g1 =>
                        rw [hg1] at hr; simp only [evalProg] at hr
                        split at hr <;> [simp at hr; split at hr <;> [simp at hr; skip]]
                        rename_i _ vx sx hx _ vr2 sr2 hr2
                        simp only [Option.some.injEq, Prod.mk.injEq] at hr; rcases hr with ⟨rfl, _⟩
                        have hxdet : evalProg 2 (.fstE (.var 1)) emptyOracle [sndWord wC, z0] =
                            some (pairWord x (fstWord wC), 2) := by
                          simpa [z0, evalUnaryOp] using evalProg_unary_of (op := .fstW) (f := 2)
                            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle [sndWord wC, z0]) (by omega)
                        have hxeq : vx = pairWord x (fstWord wC) := (evalProg_det hx hxdet).1; subst vx
                        rw [htbl_eq] at hr2
                        rcases evalProg_substOracleTable_sound B tbl htbl_agree (g1 - sx) 1 (clampVars 1 pA)
                          [pairWord x (fstWord wC)] [z0] v sr2 rfl hr2 with ⟨f', s', heB⟩
                        simp only [List.singleton_append, evalProg_clamp1_cons] at heB
                        rcases hdecA (pairWord x (fstWord wC)) with ⟨vA, sA, heA, hvbA⟩
                        have hveq : v = vA := (evalProg_det heB heA).1; subst hveq
                        have hVA : VA (pairWord x (fstWord wC)) = true := by rw [← hvbA, hsim]
                        exact (hiffA x).mpr ⟨fstWord wC, hwA, hVA⟩

/-- Reflexivity of `≤_T^{SN}`. -/
theorem snTuringRed_refl (A : Lang) : SNTuringRed A A :=
  polyTuring_imp_snTuring (inPOracle_self A)

/-- Unconditional transitivity of `≤_T^{SN}` (Long 1982, Theorem 3.1): `A ≤_T^{SN} B` and
`B ≤_T^{SN} C` imply `A ≤_T^{SN} C`. -/
theorem snTuringRed_trans {A B C : Lang} (hAB : SNTuringRed A B) (hBC : SNTuringRed B C) :
    SNTuringRed A C := by
  rw [long82_sn_turing_iff_np_inter_conp_oracle] at hAB hBC ⊢
  exact ⟨inNPOracle_trans_of_sn hAB.1 hBC.1 hBC.2, inNPOracle_trans_of_sn hAB.2 hBC.1 hBC.2⟩

/-! ### Strong Nondeterministic Truth-Table Transitivity (`≤_{tt}^{SN}`) -/

/-- Any program wrapped in `.unary .tailW (simClockProg p pbClock)` computes a total `PolyFn`. -/
theorem simClock_polyFn (p : OracleProg) (pbClock : PolyBound) :
    PolyFn (fun x => match evalProg (pbClock.eval x.length) p emptyOracle [x] with
      | some (res, _) => res | none => []) := by
  rcases simClockProg_poly p pbClock with ⟨pbTot, hsim⟩
  refine ⟨.unary .tailW (simClockProg p pbClock), pbTot.add (PolyBound.const 4),
    simClockProg_oracleFree p pbClock, fun x => ?_⟩
  rcases hsim emptyOracle x with ⟨s, hs⟩
  have hle := pbTot.le_add (PolyBound.const 4) x.length
  simp only [PolyBound.eval_const] at hle
  cases he : evalProg (pbClock.eval x.length) p emptyOracle [x] with
  | none =>
      rw [he] at hs; dsimp only at hs
      have hu := evalProg_unary_of (op := .tailW) (f := (pbTot.add (PolyBound.const 4)).eval x.length) hs (by omega)
      exact ⟨_, by simpa [evalUnaryOp, he] using hu⟩
  | some pr =>
      rcases pr with ⟨res, _⟩; rw [he] at hs; dsimp only at hs
      have hu := evalProg_unary_of (op := .tailW) (f := (pbTot.add (PolyBound.const 4)).eval x.length) hs (by omega)
      exact ⟨_, by simpa [evalUnaryOp, he] using hu⟩

/-- Any program wrapped in `.unary .tailW (simClockProg p pbClock)` decides a total `InP` language. -/
theorem simClock_inP (p : OracleProg) (pbClock : PolyBound) :
    InP (fun x => match evalProg (pbClock.eval x.length) p emptyOracle [x] with
      | some (res, _) => wordToBool res | none => false) := by
  rcases simClock_polyFn p pbClock with ⟨q, pb, hof, hcomp⟩
  refine ⟨q, pb, hof, fun x => ?_⟩
  rcases hcomp x with ⟨s, hs⟩
  refine ⟨_, s, hs, ?_⟩
  dsimp only; cases evalProg (pbClock.eval x.length) p emptyOracle [x] <;> simp [wordToBool]

/-! ## Section 2: Downward Closures and Complementation Symmetries -/

/-- Double complement of a language is the language itself. -/
theorem compLang_compLang (A : Lang) : compLang (compLang A) = A := by
  funext x; simp [compLang]

/-- `NP ∩ co-NP` is closed downward under `≤_T^{SN}` (Long 1982). -/
theorem np_inter_conp_closed_snTuring {A B : Lang} (hAB : SNTuringRed A B)
    (hBnp : InNP B) (hBconp : InCoNP B) : InNP A ∧ InCoNP A := by
  have hB : SNTuringRed B emptyOracle := (snTuring_empty_iff_np_inter_conp B).mpr ⟨hBnp, hBconp⟩
  exact (snTuring_empty_iff_np_inter_conp A).mp (snTuringRed_trans hAB hB)

/-- Helper: `PolyFn` for word concatenation of two `PolyFn` outputs. -/
theorem polyFn_append {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f x ++ g x) := by
  rcases hf with ⟨pf, pbf, hoff, hcf⟩
  rcases hg with ⟨pg, pbg, hofg, hcg⟩
  let pbTot : PolyBound := (pbf.add pbg).add ((pbf.add pbg).add (PolyBound.linear 4))
  refine ⟨.appendE pf pg, pbTot, ⟨hoff, hofg⟩, fun x => ?_⟩
  rcases hcf x with ⟨sf, hsf⟩; rcases hcg x with ⟨sg, hsg⟩
  have hlf := evalProg_length_le hsf
  have hlg := evalProg_length_le hsg
  have hsf_le := (evalProg_steps_le_fuel hsf).2
  have hsg_le := (evalProg_steps_le_fuel hsg).2
  have hadd1 := pbf.le_add pbg x.length
  have hadd2 := (pbf.add pbg).le_add ((pbf.add pbg).add (PolyBound.linear 4)) x.length
  have hadd3 := (pbf.add pbg).le_add (PolyBound.linear 4) x.length
  simp only [PolyBound.eval_linear] at hadd3
  simp only [maxEnv] at hlf hlg
  have hstep := evalProg_binary_of (op := .appendW) (f := pbTot.eval x.length) hsf hsg
    (by simp only [binOpCost]; dsimp only [pbTot]; omega)
  exact ⟨_, by simpa [evalBinOp] using hstep⟩

/-- `NP` is closed downward under `≤_m^{SN}` (Long 1982). -/
theorem np_closed_snManyOne {A B : Lang} (hAB : SNManyOneRed A B) (hB : InNP B) : InNP A := by
  rcases hAB with ⟨vp, ofn, pb1, hvp, hofn, htot, hcon⟩
  rcases hB with ⟨VB, pB, pbTB, pbWB, hofB, hdecB, hiffB⟩
  rcases polyFn_length_bound hofn with ⟨pbOut, hpbOut⟩
  have hVBinP : InP VB := ⟨pB, pbTB, hofB, hdecB⟩
  let fW1 : Word → Word := fun z => fstWord (sndWord z)
  let fW2 : Word → Word := fun z => sndWord (sndWord z)
  let fXW1 : Word → Word := fun z => pairWord (fstWord z) (fW1 z)
  let fOut : Word → Word := fun z => ofn (fXW1 z)
  have hfW1 : PolyFn fW1 := polyFn_comp polyFn_fst polyFn_snd
  have hfW2 : PolyFn fW2 := polyFn_comp polyFn_snd polyFn_snd
  have hfXW1 : PolyFn fXW1 := polyFn_pair polyFn_fst hfW1
  have hfOut : PolyFn fOut := polyFn_comp hofn hfXW1
  let V1 : Lang := fun z => vp (fXW1 z)
  let V2 : Lang := fun z => VB (pairWord (fOut z) (fW2 z))
  let V3 : Lang := fun z => decide ((fW1 z).length ≤ pb1.eval (fstWord z).length)
  let V4 : Lang := fun z => decide ((fW2 z).length ≤ pbWB.eval (fOut z).length)
  have hV1 : InP V1 := inP_comp_polyFn hvp hfXW1
  have hV2 : InP V2 := inP_comp_polyFn hVBinP (polyFn_pair hfOut hfW2)
  have hV3 : InP V3 := by
    simpa [V3, fW1] using inP_comp_polyFn (inP_snd_length_le_polyBound pb1) (polyFn_pair polyFn_fst hfW1)
  have hV4 : InP V4 := by
    simpa [V4, fW2, fOut] using inP_comp_polyFn (inP_snd_length_le_polyBound pbWB) (polyFn_pair hfOut hfW2)
  let V : Lang := fun z => ((V1 z && V2 z) && V3 z) && V4 z
  have hVinP : InP V := inP_and (inP_and (inP_and hV1 hV2) hV3) hV4
  rcases hVinP with ⟨pV, pbTV, hofV, hdecV⟩
  let pbY : PolyBound := pbOut.comp ((PolyBound.linear 2).add pb1)
  let pbW : PolyBound := (pb1.add pb1).add (pbWB.comp pbY |>.add (PolyBound.const 2))
  refine ⟨V, pV, pbTV, pbW, hofV, hdecV, fun x => ?_⟩
  constructor
  · intro hAx
    rcases htot x with ⟨w1, hw1, hvp1⟩
    have hBy : B (ofn (pairWord x w1)) = true := by rw [← hcon x w1 hw1 hvp1]; exact hAx
    rcases (hiffB (ofn (pairWord x w1))).mp hBy with ⟨w2, hw2, hVB2⟩
    refine ⟨pairWord w1 w2, ?_, ?_⟩
    · have hxw : (pairWord x w1).length ≤ ((PolyBound.linear 2).add pb1).eval x.length := by
        have ha := (PolyBound.linear 2).le_add pb1 x.length
        simp only [PolyBound.eval_linear] at ha
        rw [pairWord_length]; omega
      have hy : (ofn (pairWord x w1)).length ≤ pbY.eval x.length :=
        le_trans (hpbOut _) (le_trans (pbOut.eval_mono hxw) (pbOut.le_comp _ _))
      have hw2' : w2.length ≤ (pbWB.comp pbY).eval x.length :=
        le_trans hw2 (le_trans (pbWB.eval_mono hy) (pbWB.le_comp _ _))
      have h1 := pb1.le_add pb1 x.length
      have h2 := (pbWB.comp pbY).le_add (PolyBound.const 2) x.length
      have h3 := (pb1.add pb1).le_add ((pbWB.comp pbY).add (PolyBound.const 2)) x.length
      simp only [PolyBound.eval_const] at h2
      rw [pairWord_length]; dsimp only [pbW]; omega
    · simp only [V, V1, V2, V3, V4, fXW1, fOut, fW1, fW2, fstWord_pairWord, sndWord_pairWord,
        hvp1, hVB2, hw1, hw2, decide_true, Bool.and_self]
  · rintro ⟨w, _, hVw⟩
    simp only [V, V1, V2, V3, V4, fXW1, fOut, fW1, fW2, fstWord_pairWord, sndWord_pairWord,
      Bool.and_eq_true, decide_eq_true_eq] at hVw
    rcases hVw with ⟨⟨⟨hvp1, hVB2⟩, hw1⟩, hw2⟩
    have hBy : B (ofn (pairWord x (fstWord w))) = true :=
      (hiffB _).mpr ⟨sndWord w, hw2, hVB2⟩
    rw [hcon x (fstWord w) hw1 hvp1]; exact hBy

/-- `SNManyOneRed` preserves complements simultaneously on both sides. -/
theorem snManyOneRed_comp_both {A B : Lang} (h : SNManyOneRed A B) :
    SNManyOneRed (compLang A) (compLang B) := by
  rcases h with ⟨vp, ofn, pb, hvp, hofn, htot, hcon⟩
  exact ⟨vp, ofn, pb, hvp, hofn, htot, fun x w hw hv => by simp [compLang, hcon x w hw hv]⟩

/-- `co-NP` is closed downward under `≤_m^{SN}` (Long 1982). -/
theorem conp_closed_snManyOne {A B : Lang} (hAB : SNManyOneRed A B) (hB : InCoNP B) :
    InCoNP A :=
  np_closed_snManyOne (snManyOneRed_comp_both hAB) hB

/-- `≤_T^{SN}` is closed under complement on the left. -/
theorem snTuringRed_comp_left (A B : Lang) :
    SNTuringRed (compLang A) B ↔ SNTuringRed A B := by
  rw [long82_sn_turing_iff_np_inter_conp_oracle, long82_sn_turing_iff_np_inter_conp_oracle]
  simp only [InCoNPOracle, compLang_compLang, and_comm]

/-- `≤_T^{SN}` is closed under complement on the right. -/
theorem snTuringRed_comp_right (A B : Lang) :
    SNTuringRed A (compLang B) ↔ SNTuringRed A B := by
  have h1 : SNTuringRed (compLang B) B :=
    polyTuring_imp_snTuring (inPOracle_not (inPOracle_self B))
  have h2 : SNTuringRed B (compLang B) := by
    have hnot : InPOracle (compLang B) (compLang (compLang B)) :=
      inPOracle_not (inPOracle_self (compLang B))
    rw [compLang_compLang] at hnot
    exact polyTuring_imp_snTuring hnot
  exact ⟨fun h => snTuringRed_trans h h1, fun h => snTuringRed_trans h h2⟩

/-- Oracle-free program negating every bit of a word `var 0`. -/
def flipBitsProg : OracleProg :=
  .loopBits (.var 0) (.const [])
    (.appendE (.var 1) (.ite (.var 0) (.const [false]) (.const [true])))

private theorem evalLoop_flipBits (xs acc : Word) (env : List Word) :
    ∃ s, s ≤ xs.length * (acc.length + xs.length + 12) ∧
      evalLoop (xs.length * (acc.length + xs.length + 12)) xs acc
        (.appendE (.var 1) (.ite (.var 0) (.const [false]) (.const [true]))) emptyOracle env =
        some (acc ++ xs.map (!·), s) := by
  induction xs generalizing acc with
  | nil => exact ⟨0, by simp, by simp [evalLoop]⟩
  | cons b bs ih =>
      have hv0 := evalProg_var_of (f := 1) (by omega) 0 emptyOracle ([b] :: acc :: env)
      have hv1 := evalProg_var_of (f := 1) (by omega) 1 emptyOracle ([b] :: acc :: env)
      have hite : evalProg 5 (.ite (.var 0) (.const [false]) (.const [true]))
          emptyOracle ([b] :: acc :: env) = some ([!b], 4) := by
        cases b
        · simpa [wordToBool] using evalProg_ite_of (f := 5) (t := .const [false]) hv0
            (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle _) (by omega)
        · simpa [wordToBool] using evalProg_ite_of (f := 5) (f' := .const [true]) hv0
            (evalProg_const_of (w := [false]) (f := 2) (by simp) emptyOracle _) (by omega)
      have hst := evalProg_binary_of (op := .appendW) (f := acc.length + 10) hv1 hite
        (by simp [binOpCost]; omega)
      simp only [evalBinOp, List.getD_cons_succ, List.getD_cons_zero] at hst
      rcases ih (acc ++ [!b]) with ⟨s₂, _, he₂⟩
      have hres := evalLoop_cons_of (f := (bs.length + 1) * (acc.length + (bs.length + 1) + 12))
        hst he₂ (by simp only [List.length_append, List.length_singleton]; nlinarith)
      exact ⟨_, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
        by simpa [List.length_cons, List.map_cons, List.append_assoc] using hres⟩

/-- Bitwise negation `w ↦ w.map (!·)` is a polynomial-time function. -/
theorem flipBits_polyFn : PolyFn (fun w : Word => w.map (!·)) := by
  refine ⟨flipBitsProg, PolyBound.mk 16 2, ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩, fun x => ?_⟩
  rcases evalLoop_flipBits x [] [x] with ⟨s, _, he⟩
  have hres := evalProg_loopBits_of (f := (PolyBound.mk 16 2).eval x.length)
    (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [x])
    (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle [x])
    he (by simp only [PolyBound.eval, List.length_nil, Nat.zero_add]; nlinarith)
  exact ⟨_, by simpa [flipBitsProg] using hres⟩

/-- `≤_{tt}^{SN}` is closed under complement on the left. -/
theorem snTruthTableRed_comp_left (A B : Lang) :
    SNTruthTableRed (compLang A) B ↔ SNTruthTableRed A B := by
  have fwd : ∀ X Y, SNTruthTableRed X Y → SNTruthTableRed (compLang X) Y := by
    intro X Y h
    rcases h with ⟨vp, qf, ep, pb, hvp, hqf, hep, htot, hcon⟩
    exact ⟨vp, qf, compLang ep, pb, hvp, hqf, inP_not hep, htot,
      fun x w hw hv => by simp [compLang, hcon x w hw hv]⟩
  exact ⟨fun h => by rw [← compLang_compLang A]; exact fwd _ _ h, fwd A B⟩

/-- `≤_{tt}^{SN}` is closed under complement on the right. -/
theorem snTruthTableRed_comp_right (A B : Lang) :
    SNTruthTableRed A (compLang B) ↔ SNTruthTableRed A B := by
  have fwd : ∀ X Y, SNTruthTableRed X Y → SNTruthTableRed X (compLang Y) := by
    intro X Y h
    rcases h with ⟨vp, qf, ep, pb, hvp, hqf, hep, htot, hcon⟩
    let ep' : Lang := fun z => ep (pairWord (fstWord z) ((sndWord z).map (!·)))
    have hep' : InP ep' :=
      inP_comp_polyFn hep (polyFn_pair polyFn_fst (polyFn_comp flipBits_polyFn polyFn_snd))
    refine ⟨vp, qf, ep', pb, hvp, hqf, hep', htot, fun x w hw hv => ?_⟩
    have hmap : ((decodeWordList (qf (pairWord x w))).map (compLang Y)).map (!·) =
        (decodeWordList (qf (pairWord x w))).map Y := by
      simp [List.map_map, compLang, Function.comp]
    simpa [ep', hmap] using hcon x w hw hv
  exact ⟨fun h => by rw [← compLang_compLang B]; exact fwd _ _ h, fwd A B⟩

/-- **Downward Closures and Complementation Symmetries (Long 1982)**:
`NP ∩ co-NP` is closed downward under `≤_T^{SN}`; `NP` and `co-NP` are closed downward under
`≤_m^{SN}`; and both `≤_{tt}^{SN}` and `≤_T^{SN}` are invariant under complement on either side. -/
theorem long82_downward_closures :
    (∀ A B, SNTuringRed A B → InNP B → InCoNP B → InNP A ∧ InCoNP A) ∧
    (∀ A B, SNManyOneRed A B → InNP B → InNP A) ∧
    (∀ A B, SNManyOneRed A B → InCoNP B → InCoNP A) ∧
    (∀ A B, SNTuringRed (compLang A) B ↔ SNTuringRed A B) ∧
    (∀ A B, SNTuringRed A (compLang B) ↔ SNTuringRed A B) ∧
    (∀ A B, SNTruthTableRed (compLang A) B ↔ SNTruthTableRed A B) ∧
    (∀ A B, SNTruthTableRed A (compLang B) ↔ SNTruthTableRed A B) :=
  ⟨fun _ _ => np_inter_conp_closed_snTuring, fun _ _ => np_closed_snManyOne,
    fun _ _ => conp_closed_snManyOne, snTuringRed_comp_left, snTuringRed_comp_right,
    snTruthTableRed_comp_left, snTruthTableRed_comp_right⟩

/-! ## Section 3: Exact Structural Collapse Equivalences and Schöning's `H_1` Characterization -/

/-- Every language reduces to its complement via `≤_{1-tt}^p`. -/
theorem polyBtt1_comp (L : Lang) : PolyBttRed 1 (compLang L) L := by
  have hq : PolyFn (fun x => encodeWordList [x]) := by
    simpa [encodeWordList] using polyFn_pair polyFn_id (polyFn_const [])
  have he : InP (fun z => !(wordToBool (sndWord z))) := by
    have hpos : InP (fun z => wordToBool (sndWord z)) :=
      ⟨.sndE (.var 0), PolyBound.const 4, trivial, fun z =>
        ⟨sndWord z, 2, evalProg_unary_of (op := .sndW) (f := 8)
          (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega), rfl⟩⟩
    exact inP_not hpos
  refine ⟨fun x => encodeWordList [x], fun z => !(wordToBool (sndWord z)), hq, he,
    fun x => by rw [decodeWordList_encodeWordList]; simp,
    fun x => by rw [decodeWordList_encodeWordList]; simp [compLang]⟩

/-- **`NP` downward closure under `≤_T^{SN}` or `≤_{1-tt}^p` characterizes `NP = co-NP`** (Long 1982). -/
theorem long82_np_closed_sn_turing_iff_np_eq_conp :
    ((∀ A B, SNTuringRed A B → InNP B → InNP A) ↔
      (∀ A B, PolyBttRed 1 A B → InNP B → InNP A)) ∧
    ((∀ A B, PolyBttRed 1 A B → InNP B → InNP A) ↔
      (∀ L, InNP L ↔ InCoNP L)) := by
  have h12 : (∀ A B, SNTuringRed A B → InNP B → InNP A) →
      (∀ A B, PolyBttRed 1 A B → InNP B → InNP A) := fun h A B hred hB =>
    h A B (snTruthTable_imp_snTuring (snBtt_imp_snTruthTable (polyBtt_imp_snBtt hred))) hB
  have h23 : (∀ A B, PolyBttRed 1 A B → InNP B → InNP A) → (∀ L, InNP L ↔ InCoNP L) := by
    intro h L
    constructor
    · intro hL; exact h (compLang L) L (polyBtt1_comp L) hL
    · intro hL; rw [← compLang_compLang L]; exact h (compLang (compLang L)) (compLang L) (polyBtt1_comp _) hL
  have h31 : (∀ L, InNP L ↔ InCoNP L) → (∀ A B, SNTuringRed A B → InNP B → InNP A) := by
    intro h A B hAB hB
    exact (np_inter_conp_closed_snTuring hAB hB ((h B).mp hB)).1
  exact ⟨⟨h12, fun h => h31 (h23 h)⟩, ⟨h23, fun h => h12 (h31 h)⟩⟩

/-- **`≤_T^{SN}` collapses to `NP`-oracle reducibility iff `NP^B = co-NP^B`**, and at the empty
oracle `≤_T^{SN} ∅` equals `NP` iff `NP = co-NP` (Long 1982). -/
theorem long82_sn_turing_eq_np_oracle_iff_np_eq_conp :
    ((∀ A, SNTuringRed A emptyOracle ↔ InNP A) ↔ (∀ L, InNP L ↔ InCoNP L)) ∧
    ((∀ A B, SNTuringRed A B ↔ InNPOracle B A) ↔
      (∀ B L, InNPOracle B L ↔ InCoNPOracle B L)) := by
  constructor
  · constructor
    · intro h L
      have h1 : ∀ X, InNP X → InCoNP X := fun X hX =>
        ((snTuring_empty_iff_np_inter_conp X).mp ((h X).mpr hX)).2
      exact ⟨h1 L, fun hco => by
        have := h1 (compLang L) hco; simpa [InCoNP, compLang_compLang] using this⟩
    · intro h A
      rw [snTuring_empty_iff_np_inter_conp]
      exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, (h A).mp h1⟩⟩
  · constructor
    · intro h B L
      have h1 : ∀ X, InNPOracle B X → InCoNPOracle B X := fun X hX =>
        ((long82_sn_turing_iff_np_inter_conp_oracle X B).mp ((h X B).mpr hX)).2
      exact ⟨h1 L, fun hco => by
        have := h1 (compLang L) hco; simpa [InCoNPOracle, compLang_compLang] using this⟩
    · intro h A B
      rw [long82_sn_turing_iff_np_inter_conp_oracle]
      exact ⟨fun h1 => h1.1, fun h1 => ⟨h1, (h B A).mp h1⟩⟩

/-- Inner step of deterministic lexicographic prefix-search witness selector under `P = NP`. -/
private abbrev lexSearchStep (pV pPref : OracleProg) : OracleProg :=
  .ite (.letE (.pairE (.var 2) (.var 1)) (clampVars 1 pV))
    (.var 1)
    (.ite (.letE (.pairE (.var 2) (.appendE (.var 1) (.const [false]))) (clampVars 1 pPref))
      (.appendE (.var 1) (.const [false]))
      (.appendE (.var 1) (.const [true])))

/-- Deterministic prefix-search program finding a valid `SNManyOneRed` witness when `P = NP`. -/
private def lexSearchProg (pV pPref : OracleProg) (pb : PolyBound) : OracleProg :=
  .loopBits (polyPadProg pb) (.const []) (lexSearchStep pV pPref)

private theorem evalLoop_lexSearch {vp prefV : Lang} {pV pPref : OracleProg}
    {pb pbV pbPref : PolyBound}
    (hV : DecidesInPoly pV emptyOracle pbV vp)
    (hPref : DecidesInPoly pPref emptyOracle pbPref prefV)
    (hPrefSpec : ∀ x pref, prefV (pairWord x pref) = true ↔
      ∃ suf, (pref ++ suf).length ≤ pb.eval x.length ∧ vp (pairWord x (pref ++ suf)) = true)
    (x : Word) :
    let B := pb.eval x.length
    let S := pbV.eval (2 * x.length + B + 1) + pbPref.eval (2 * x.length + B + 2) + 4 * x.length + 4 * B + 40
    ∀ (bs acc : Word),
      acc.length ≤ B →
      (vp (pairWord x acc) = true ∨ acc.length + bs.length = B) →
      (∃ suf, suf.length ≤ bs.length ∧ (acc ++ suf).length ≤ B ∧ vp (pairWord x (acc ++ suf)) = true) →
      ∃ out s, s ≤ bs.length * S ∧
        evalLoop (bs.length * S) bs acc (lexSearchStep pV pPref) emptyOracle [x] = some (out, s) ∧
        out.length ≤ B ∧ vp (pairWord x out) = true := by
  intro B S bs
  induction bs with
  | nil =>
      intro acc hacc _ hex
      rcases hex with ⟨suf, hsuf, _, hvp⟩
      have hnil : suf = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_nil] at hsuf; omega)
      subst hnil; simp only [List.append_nil] at hvp
      exact ⟨acc, 0, by simp, by simp [evalLoop], hacc, hvp⟩
  | cons b bs ih =>
      intro acc hacc hinv hex
      let env1 : List Word := [b] :: acc :: [x]
      have hxw_le : (pairWord x acc).length ≤ 2 * x.length + B + 1 := by rw [pairWord_length]; omega
      have hxw0_le : (pairWord x (acc ++ [false])).length ≤ 2 * x.length + B + 2 := by
        rw [pairWord_length, List.length_append, List.length_singleton]; omega
      have hpr1 := evalProg_binary_of (op := .pairW) (f := 2 * x.length + acc.length + 6)
        (evalProg_var_of (f := 1) (by omega) 2 emptyOracle env1)
        (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1)
        (by simp [binOpCost, env1]; omega)
      rcases hV (pairWord x acc) with ⟨v1, s1, hv1, hvb1⟩
      have hv1' : evalProg (pbV.eval (2 * x.length + B + 1)) (clampVars 1 pV) emptyOracle
          (pairWord x acc :: env1) = some (v1, s1) := by
        have hc1 := evalProg_env_append (pbV.eval (pairWord x acc).length) 1 (clampVars 1 pV)
          emptyOracle [pairWord x acc] env1 (clampVars_maxVar 1 pV) rfl
        have hc2 := evalProg_clampVars (pbV.eval (pairWord x acc).length) 1 pV emptyOracle
          [pairWord x acc] (by simp)
        rw [List.singleton_append] at hc1
        exact evalProg_mono (pbV.eval_mono hxw_le) (by rw [hc1, hc2]; exact hv1)
      have hlet1 := evalProg_letE_of (f := pbV.eval (2 * x.length + B + 1) + 2 * x.length + B + 10)
        hpr1 hv1' (by omega)
      by_cases hvp_acc : vp (pairWord x acc) = true
      · have hv1t : wordToBool v1 = true := by rw [hvb1, hvp_acc]
        have hkeep := evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1
        have hst := evalProg_ite_of (f := pbV.eval (2 * x.length + B + 1) + 2 * x.length + B + 14)
          (f' := .ite (.letE (.pairE (.var 2) (.appendE (.var 1) (.const [false]))) (clampVars 1 pPref))
            (.appendE (.var 1) (.const [false])) (.appendE (.var 1) (.const [true])))
          hlet1 (by simpa [hv1t] using hkeep) (by omega)
        rcases ih acc hacc (Or.inl hvp_acc) ⟨[], by simp, by simpa using hacc, by simpa using hvp_acc⟩
          with ⟨out, s₂, _, he₂, houtB, houtV⟩
        have hres := evalLoop_cons_of (f := (bs.length + 1) * S) hst he₂
          (by dsimp only [S]; nlinarith)
        exact ⟨out, _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
          by simpa [List.length_cons, env1] using hres, houtB, houtV⟩
      · have hv1f : wordToBool v1 = false := by
          rw [hvb1]; exact Bool.eq_false_iff.mpr hvp_acc
        have hsumB : acc.length + (bs.length + 1) = B := by
          rcases hinv with ht | heq
          · exact absurd ht hvp_acc
          · simpa using heq
        have happ0 := evalProg_binary_of (op := .appendW) (f := acc.length + 6)
          (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1)
          (evalProg_const_of (w := [false]) (f := 2) (by simp) emptyOracle env1)
          (by simp [binOpCost, env1]; omega)
        have hpr2 := evalProg_binary_of (op := .pairW) (f := 2 * x.length + 2 * acc.length + 14)
          (evalProg_var_of (f := 1) (by omega) 2 emptyOracle env1) happ0
          (by simp [binOpCost, evalBinOp, env1]; omega)
        rcases hPref (pairWord x (acc ++ [false])) with ⟨v2, s2, hv2, hvb2⟩
        have hv2' : evalProg (pbPref.eval (2 * x.length + B + 2)) (clampVars 1 pPref) emptyOracle
            (pairWord x (acc ++ [false]) :: env1) = some (v2, s2) := by
          have hc1 := evalProg_env_append (pbPref.eval (pairWord x (acc ++ [false])).length) 1
            (clampVars 1 pPref) emptyOracle [pairWord x (acc ++ [false])] env1
            (clampVars_maxVar 1 pPref) rfl
          have hc2 := evalProg_clampVars (pbPref.eval (pairWord x (acc ++ [false])).length) 1
            pPref emptyOracle [pairWord x (acc ++ [false])] (by simp)
          rw [List.singleton_append] at hc1
          exact evalProg_mono (pbPref.eval_mono hxw0_le) (by rw [hc1, hc2]; exact hv2)
        have hlet2 := evalProg_letE_of
          (f := pbPref.eval (2 * x.length + B + 2) + 2 * x.length + 2 * B + 18) hpr2 hv2' (by omega)
        by_cases hpf0 : prefV (pairWord x (acc ++ [false])) = true
        · have hv2t : wordToBool v2 = true := by rw [hvb2, hpf0]
          have hite2 := evalProg_ite_of
            (f := pbPref.eval (2 * x.length + B + 2) + 2 * x.length + 3 * B + 26)
            (f' := .appendE (.var 1) (.const [true])) hlet2 (by simpa [hv2t] using happ0) (by omega)
          have hst := evalProg_ite_of
            (f := pbV.eval (2 * x.length + B + 1) + pbPref.eval (2 * x.length + B + 2) +
              4 * x.length + 4 * B + 38)
            (t := .var 1) hlet1 (by simpa [hv1f] using hite2) (by omega)
          rcases (hPrefSpec x (acc ++ [false])).mp hpf0 with ⟨suf', hsuf'len, hvp'⟩
          have hacc0 : (acc ++ [false]).length ≤ B := by simp; omega
          have hinv0 : vp (pairWord x (acc ++ [false])) = true ∨ (acc ++ [false]).length + bs.length = B :=
            Or.inr (by simp; omega)
          have hsuf'bs : suf'.length ≤ bs.length := by
            simp only [List.length_append, List.length_singleton] at hsuf'len; omega
          rcases ih (acc ++ [false]) hacc0 hinv0 ⟨suf', hsuf'bs, by simpa using hsuf'len, by simpa using hvp'⟩
            with ⟨out, s₂, _, he₂, houtB, houtV⟩
          have hres := evalLoop_cons_of (f := (bs.length + 1) * S) hst he₂
            (by dsimp only [S]; nlinarith)
          exact ⟨out, _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
            by simpa [List.length_cons, env1] using hres, houtB, houtV⟩
        · have hv2f : wordToBool v2 = false := by rw [hvb2]; exact Bool.eq_false_iff.mpr hpf0
          have happ1 := evalProg_binary_of (op := .appendW) (f := acc.length + 6)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle env1)
            (evalProg_const_of (w := [true]) (f := 2) (by simp) emptyOracle env1)
            (by simp [binOpCost, env1]; omega)
          have hite2 := evalProg_ite_of
            (f := pbPref.eval (2 * x.length + B + 2) + 2 * x.length + 3 * B + 26)
            (t := .appendE (.var 1) (.const [false])) hlet2 (by simpa [hv2f] using happ1) (by omega)
          have hst := evalProg_ite_of
            (f := pbV.eval (2 * x.length + B + 1) + pbPref.eval (2 * x.length + B + 2) +
              4 * x.length + 4 * B + 38)
            (t := .var 1) hlet1 (by simpa [hv1f] using hite2) (by omega)
          rcases hex with ⟨suf, hsufLen, hsufB, hvpS⟩
          cases suf with
          | nil => simp only [List.append_nil] at hvpS; exact absurd hvpS hvp_acc
          | cons bit suf' =>
              cases bit with
              | false =>
                  have hcon : prefV (pairWord x (acc ++ [false])) = true :=
                    (hPrefSpec x (acc ++ [false])).mpr ⟨suf', by simpa [List.append_assoc] using hsufB,
                      by simpa [List.append_assoc] using hvpS⟩
                  exact absurd hcon hpf0
              | true =>
                  have hacc1 : (acc ++ [true]).length ≤ B := by simp; omega
                  have hinv1 : vp (pairWord x (acc ++ [true])) = true ∨ (acc ++ [true]).length + bs.length = B :=
                    Or.inr (by simp; omega)
                  have hsuf'bs : suf'.length ≤ bs.length := by simp at hsufLen; omega
                  rcases ih (acc ++ [true]) hacc1 hinv1
                    ⟨suf', hsuf'bs, by simpa [List.append_assoc] using hsufB,
                      by simpa [List.append_assoc] using hvpS⟩
                    with ⟨out, s₂, _, he₂, houtB, houtV⟩
                  have hres := evalLoop_cons_of (f := (bs.length + 1) * S) hst he₂
                    (by dsimp only [S]; nlinarith)
                  exact ⟨out, _, by simp only [List.length_cons]; exact evalLoop_steps_le_fuel hres,
                    by simpa [List.length_cons, env1] using hres, houtB, houtV⟩

/-- **`P = NP` collapses `≤_m^{SN}` to `≤_m^p`** (Long 1982): every total strong nondeterministic
many-one generator admits a deterministic polynomial-time prefix-search selector when `P = NP`. -/
theorem long82_p_eq_np_collapses_sn_manyOne (hPNP : ∀ L, InNP L → InP L) (A B : Lang) :
    SNManyOneRed A B ↔ PolyManyOneRed A B := by
  constructor
  · intro hSN
    rcases hSN with ⟨vp, ofn, pb, hvp, hofn, htot, hcon⟩
    classical
    let prefV : Lang := fun z =>
      decide (∃ suf : Word, (sndWord z ++ suf).length ≤ pb.eval (fstWord z).length ∧
        vp (pairWord (fstWord z) (sndWord z ++ suf)) = true)
    have hPrefSpec : ∀ x pref, prefV (pairWord x pref) = true ↔
        ∃ suf, (pref ++ suf).length ≤ pb.eval x.length ∧ vp (pairWord x (pref ++ suf)) = true := by
      intro x pref; simp [prefV]
    have hPrefNP : InNP prefV := by
      let fFull : Word → Word := fun u => sndWord (fstWord u) ++ sndWord u
      have hfFull : PolyFn fFull :=
        polyFn_append (polyFn_comp polyFn_snd polyFn_fst) polyFn_snd
      let fX : Word → Word := fun u => fstWord (fstWord u)
      have hfX : PolyFn fX := polyFn_comp polyFn_fst polyFn_fst
      let V1 : Lang := fun u => decide ((fFull u).length ≤ pb.eval (fX u).length)
      let V2 : Lang := fun u => vp (pairWord (fX u) (fFull u))
      have hV1 : InP V1 := by
        simpa [V1, fFull, fX] using inP_comp_polyFn (inP_snd_length_le_polyBound pb) (polyFn_pair hfX hfFull)
      have hV2 : InP V2 := inP_comp_polyFn hvp (polyFn_pair hfX hfFull)
      rcases inP_and hV1 hV2 with ⟨pU, pbTU, hofU, hdecU⟩
      refine ⟨fun u => V1 u && V2 u, pU, pbTU, pb, hofU, hdecU, fun z => ?_⟩
      simp only [prefV, decide_eq_true_eq, V1, V2, fFull, fX, fstWord_pairWord, sndWord_pairWord,
        Bool.and_eq_true]
      constructor
      · rintro ⟨suf, hlen, hvp'⟩
        have hfx_le : (fstWord z).length ≤ z.length := fstWord_length_le z
        have hsuf_le : suf.length ≤ pb.eval z.length :=
          le_trans (by simp only [List.length_append] at hlen; omega) (pb.eval_mono hfx_le)
        exact ⟨suf, hsuf_le, hlen, hvp'⟩
      · rintro ⟨suf, _, hlen, hvp'⟩; exact ⟨suf, hlen, hvp'⟩
    rcases hvp with ⟨pV, pbV, hofV, hdecV⟩
    rcases hPNP prefV hPrefNP with ⟨pPref, pbPref, hofPref, hdecPref⟩
    rcases polyPadProg_poly pb with ⟨pbPadT, hPad⟩
    let pbArg : PolyBound := (PolyBound.linear 2).add (pb.add (PolyBound.const 2))
    let pbS : PolyBound := (pbV.comp pbArg).add ((pbPref.comp pbArg).add
      ((PolyBound.linear 4).add ((pb.mul (PolyBound.const 4)).add (PolyBound.const 40))))
    let pbClock : PolyBound := pbPadT.add ((pb.mul pbS).add (PolyBound.const 10))
    let selFn : Word → Word := fun x =>
      match evalProg (pbClock.eval x.length) (lexSearchProg pV pPref pb) emptyOracle [x] with
      | some (out, _) => out | none => []
    have hSelPoly : PolyFn selFn := simClock_polyFn (lexSearchProg pV pPref pb) pbClock
    have hSelSpec : ∀ x, (selFn x).length ≤ pb.eval x.length ∧ vp (pairWord x (selFn x)) = true := by
      intro x
      rcases hPad emptyOracle x with ⟨bs, sPad, hPadE, hbsLen⟩
      rcases htot x with ⟨w0, hw0, hvp0⟩
      have hhex : ∃ suf, suf.length ≤ bs.length ∧ ([] ++ suf).length ≤ pb.eval x.length ∧
          vp (pairWord x ([] ++ suf)) = true := ⟨w0, by omega, by simpa using hw0, by simpa using hvp0⟩
      rcases evalLoop_lexSearch hdecV hdecPref hPrefSpec x bs [] (by simp)
        (Or.inr (by simp [hbsLen])) hhex with ⟨out, sL, _, hLE, houtB, houtV⟩
      have harg1 : 2 * x.length + pb.eval x.length + 1 ≤ pbArg.eval x.length := by
        have h1 := (PolyBound.linear 2).le_add (pb.add (PolyBound.const 2)) x.length
        have h2 := pb.le_add (PolyBound.const 2) x.length
        simp only [PolyBound.eval_linear, PolyBound.eval_const] at h1 h2; dsimp only [pbArg]; omega
      have harg2 : 2 * x.length + pb.eval x.length + 2 ≤ pbArg.eval x.length := by
        have h1 := (PolyBound.linear 2).le_add (pb.add (PolyBound.const 2)) x.length
        have h2 := pb.le_add (PolyBound.const 2) x.length
        simp only [PolyBound.eval_linear, PolyBound.eval_const] at h1 h2; dsimp only [pbArg]; omega
      have hVle : pbV.eval (2 * x.length + pb.eval x.length + 1) ≤ (pbV.comp pbArg).eval x.length :=
        le_trans (pbV.eval_mono harg1) (pbV.le_comp pbArg x.length)
      have hPle : pbPref.eval (2 * x.length + pb.eval x.length + 2) ≤ (pbPref.comp pbArg).eval x.length :=
        le_trans (pbPref.eval_mono harg2) (pbPref.le_comp pbArg x.length)
      have hSle : pbV.eval (2 * x.length + pb.eval x.length + 1) +
          pbPref.eval (2 * x.length + pb.eval x.length + 2) +
          4 * x.length + 4 * pb.eval x.length + 40 ≤ pbS.eval x.length := by
        have ha1 := (pbV.comp pbArg).le_add
          ((pbPref.comp pbArg).add ((PolyBound.linear 4).add ((pb.mul (PolyBound.const 4)).add (PolyBound.const 40))))
          x.length
        have ha2 := (pbPref.comp pbArg).le_add
          ((PolyBound.linear 4).add ((pb.mul (PolyBound.const 4)).add (PolyBound.const 40))) x.length
        have ha3 := (PolyBound.linear 4).le_add ((pb.mul (PolyBound.const 4)).add (PolyBound.const 40)) x.length
        have ha4 := (pb.mul (PolyBound.const 4)).le_add (PolyBound.const 40) x.length
        have hm := pb.le_mul (PolyBound.const 4) x.length
        simp only [PolyBound.eval_linear, PolyBound.eval_const] at ha3 ha4 hm
        dsimp only [pbS]; omega
      have hClk : pbPadT.eval x.length + 1 +
          bs.length * (pbV.eval (2 * x.length + pb.eval x.length + 1) +
            pbPref.eval (2 * x.length + pb.eval x.length + 2) +
            4 * x.length + 4 * pb.eval x.length + 40) + 1 ≤ pbClock.eval x.length := by
        have hm := pb.le_mul pbS x.length
        have hmul : bs.length * (pbV.eval (2 * x.length + pb.eval x.length + 1) +
            pbPref.eval (2 * x.length + pb.eval x.length + 2) +
            4 * x.length + 4 * pb.eval x.length + 40) ≤ (pb.mul pbS).eval x.length := by
          rw [hbsLen]; exact le_trans (Nat.mul_le_mul_left _ hSle) hm
        have hc1 := pbPadT.le_add ((pb.mul pbS).add (PolyBound.const 10)) x.length
        have hc2 := (pb.mul pbS).le_add (PolyBound.const 10) x.length
        simp only [PolyBound.eval_const] at hc2
        dsimp only [pbClock]; omega
      have hEval := evalProg_loopBits_of (f := pbClock.eval x.length) hPadE
        (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle [x]) hLE hClk
      have hEq : selFn x = out := by dsimp only [selFn]; rw [lexSearchProg, hEval]
      rw [hEq]; exact ⟨houtB, houtV⟩
    refine ⟨fun x => ofn (pairWord x (selFn x)), polyFn_comp hofn (polyFn_pair polyFn_id hSelPoly), fun x => ?_⟩
    exact hcon x (selFn x) (hSelSpec x).1 (hSelSpec x).2
  · exact polyManyOne_imp_snManyOne

/-- Canonical `≤_m^p`-complete universal `NP` language `univNP`: on `u = pairWord (pairWord code x) pad`,
accepts iff there exists a witness `w` with `|w| ≤ |pad|` such that `decodeProg (bitsToNat code)`
halts within `|pad|` steps on `pairWord x w` with a truthy output word. -/
noncomputable def univNP : Lang := fun u =>
  letI := Classical.dec
  decide (∃ w : Word, w.length ≤ (sndWord u).length ∧
    (match evalProg (sndWord u).length (decodeProg (bitsToNat (fstWord (fstWord u))))
        emptyOracle [pairWord (sndWord (fstWord u)) w] with
      | some (v, _) => wordToBool v
      | none => false) = true)

/-- The canonical universal `NP` language belongs to `NP`. -/
theorem univNP_inNP : InNP univNP := by
  let pU : OracleProg :=
    .unary .tailW
      (.simProg (.fstE (.fstE (.fstE (.var 0))))
        (.pairE (.sndE (.fstE (.fstE (.var 0)))) (.sndE (.var 0)))
        (.sndE (.fstE (.var 0))))
  let V : Lang := fun z =>
    match evalProg (sndWord (fstWord z)).length
        (decodeProg (bitsToNat (fstWord (fstWord (fstWord z)))))
        emptyOracle [pairWord (sndWord (fstWord (fstWord z))) (sndWord z)] with
    | some (v, _) => wordToBool v | none => false
  have hof : OracleFree pU := by simp [pU, OracleFree]
  have hdec : DecidesInPoly pU emptyOracle (PolyBound.linear 32) V := by
    intro z
    have hf1 := fstWord_length_le z
    have hf2 := fstWord_length_le (fstWord z)
    have hs1 := sndWord_length_le z
    have hs2 := sndWord_length_le (fstWord z)
    have hs3 := sndWord_length_le (fstWord (fstWord z))
    have hc := evalProg_unary_of (op := .fstW) (f := 4)
      (evalProg_unary_of (op := .fstW) (f := 3)
        (evalProg_unary_of (op := .fstW) (f := 2)
          (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)) (by omega)) (by omega)
    have ha1 := evalProg_unary_of (op := .sndW) (f := 4)
      (evalProg_unary_of (op := .fstW) (f := 3)
        (evalProg_unary_of (op := .fstW) (f := 2)
          (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)) (by omega)) (by omega)
    have ha2 := evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)
    have ha := evalProg_binary_of (op := .pairW) (f := 2 * z.length + z.length + 10) ha1 ha2
      (by simp [binOpCost, evalUnaryOp]; omega)
    have hb := evalProg_unary_of (op := .sndW) (f := 3)
      (evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)) (by omega)
    have hsim := evalProg_simProg_of (f := 5 * z.length + 24) hc ha hb (by simp [evalUnaryOp]; omega)
    simp only [evalUnaryOp, evalBinOp, List.getD_cons_zero] at hsim
    cases he : evalProg (sndWord (fstWord z)).length
        (decodeProg (bitsToNat (fstWord (fstWord (fstWord z)))))
        emptyOracle [pairWord (sndWord (fstWord (fstWord z))) (sndWord z)] with
    | none =>
        rw [he] at hsim; dsimp only at hsim
        have hres := evalProg_unary_of (op := .tailW) (f := (PolyBound.linear 32).eval z.length)
          hsim (by simp [PolyBound.eval_linear]; omega)
        exact ⟨_, _, hres, by simp [V, he, evalUnaryOp, wordToBool]⟩
    | some pr =>
        rcases pr with ⟨v, _⟩; rw [he] at hsim; dsimp only at hsim
        have hres := evalProg_unary_of (op := .tailW) (f := (PolyBound.linear 32).eval z.length)
          hsim (by simp [PolyBound.eval_linear]; omega)
        exact ⟨_, _, hres, by simp [V, he, evalUnaryOp]⟩
  have hleCheck : InP (fun z => decide ((sndWord z).length ≤ (sndWord (fstWord z)).length)) := by
    let pC : OracleProg :=
      .eqWord (.loopBits (.sndE (.fstE (.var 0))) (.sndE (.var 0)) (.unary .tailW (.var 1))) (.const [])
    have hloop : ∀ (xs acc : Word) (env : List Word),
        evalLoop (xs.length * 4) xs acc (.unary .tailW (.var 1)) emptyOracle env =
          some (acc.drop xs.length, xs.length * 3) := by
      intro xs; induction xs with
      | nil => intro acc env; simp [evalLoop]
      | cons b bs ih =>
          intro acc env
          have hst := evalProg_unary_of (op := .tailW) (f := 2)
            (evalProg_var_of (f := 1) (by omega) 1 emptyOracle ([b] :: acc :: env)) (by omega)
          have h1 := evalLoop_cons_of (f := (bs.length + 1) * 4) hst (ih acc.tail env) (by omega)
          have hst3 : 2 + bs.length * 3 + 1 = bs.length * 3 + 3 := by omega
          simpa [List.length_cons, evalUnaryOp, Nat.add_mul, hst3] using h1
    refine ⟨pC, PolyBound.linear 16, ⟨⟨trivial, trivial, trivial⟩, trivial⟩, fun z => ?_⟩
    have hs1 := sndWord_length_le (fstWord z); have hf1 := fstWord_length_le z
    have h1 := evalProg_unary_of (op := .sndW) (f := 3)
      (evalProg_unary_of (op := .fstW) (f := 2)
        (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)) (by omega)
    have h2 := evalProg_unary_of (op := .sndW) (f := 2)
      (evalProg_var_of (f := 1) (by omega) 0 emptyOracle [z]) (by omega)
    have hL := evalProg_loopBits_of (f := 4 * z.length + 10) h1 h2
      (by simpa [evalUnaryOp] using hloop (sndWord (fstWord z)) (sndWord z) [z]) (by omega)
    have hC := evalProg_binary_of (op := .eqWord) (f := (PolyBound.linear 16).eval z.length) hL
      (evalProg_const_of (w := []) (f := 1) (by simp) emptyOracle [z])
      (by simp [binOpCost, PolyBound.eval_linear]; omega)
    refine ⟨_, _, hC, ?_⟩
    have hnil : (sndWord z).drop (sndWord (fstWord z)).length == [] ↔
        (sndWord z).length ≤ (sndWord (fstWord z)).length := by
      simp [List.drop_eq_nil_iff]
    by_cases h : (sndWord z).length ≤ (sndWord (fstWord z)).length
    · have ht : ((sndWord z).drop (sndWord (fstWord z)).length == []) = true := hnil.mpr h
      simp [evalBinOp, wordToBool, ht, h]
    · have hf : ((sndWord z).drop (sndWord (fstWord z)).length == []) = false :=
        Bool.eq_false_iff.mpr fun ht => h (hnil.mp ht)
      simp [evalBinOp, wordToBool, hf, h]
  rcases inP_and ⟨pU, PolyBound.linear 32, hof, hdec⟩ hleCheck with ⟨pAll, pbAll, hofAll, hdecAll⟩
  refine ⟨fun z => V z && decide ((sndWord z).length ≤ (sndWord (fstWord z)).length),
    pAll, pbAll, PolyBound.linear 1, hofAll, hdecAll, fun u => ?_⟩
  simp only [univNP, decide_eq_true_eq, V, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true]
  constructor
  · rintro ⟨w, hw, hok⟩
    have hsu : (sndWord u).length ≤ (PolyBound.linear 1).eval u.length := by
      have := sndWord_length_le u; simp [PolyBound.eval_linear]; omega
    exact ⟨w, le_trans hw hsu, hok, hw⟩
  · rintro ⟨w, _, hok, hw⟩; exact ⟨w, hw, hok⟩

/-- Every language in `NP` reduces to `univNP` via `≤_m^p`. -/
theorem univNP_np_complete {L : Lang} (hL : InNP L) : PolyManyOneRed L univNP := by
  rcases hL with ⟨V, p, pbT, pbW, hof, hdec, hiff⟩
  have hVG : InP (fun z => V z && decide ((sndWord z).length ≤ pbW.eval (fstWord z).length)) :=
    inP_and ⟨p, pbT, hof, hdec⟩ (inP_snd_length_le_polyBound pbW)
  rcases hVG with ⟨pG, pbTG, _, hdecG⟩
  let pbPad : PolyBound := (pbTG.comp ((PolyBound.linear 2).add pbW)).add pbW
  rcases polyPadProg_poly pbPad with ⟨pbPadT, hPad⟩
  let padFn : Word → Word := fun x =>
    match evalProg (pbPadT.eval x.length) (polyPadProg pbPad) emptyOracle [x] with
    | some (v, _) => v | none => []
  have hPadPoly : PolyFn padFn := simClock_polyFn (polyPadProg pbPad) pbPadT
  have hPadLen : ∀ x, (padFn x).length = pbPad.eval x.length := by
    intro x; rcases hPad emptyOracle x with ⟨v, s, he, hlen⟩
    dsimp only [padFn]; rw [he]; exact hlen
  let f : Word → Word := fun x => pairWord (pairWord (natToBits (encodeProg pG)) x) (padFn x)
  have hf : PolyFn f := polyFn_pair (polyFn_pair (polyFn_const _) polyFn_id) hPadPoly
  refine ⟨f, hf, fun x => ?_⟩
  apply Bool.eq_iff_iff.mpr
  simp only [univNP, f, fstWord_pairWord, sndWord_pairWord, bitsToNat_natToBits,
    decodeProg_encodeProg, decide_eq_true_eq, hPadLen, hiff x]
  have hpbW_le : pbW.eval x.length ≤ pbPad.eval x.length := by
    have := (pbTG.comp ((PolyBound.linear 2).add pbW)).le_add pbW x.length; dsimp only [pbPad]; omega
  constructor
  · rintro ⟨w, hw, hV⟩
    rcases hdecG (pairWord x w) with ⟨v, s, he, hvb⟩
    have hxw : (pairWord x w).length ≤ ((PolyBound.linear 2).add pbW).eval x.length := by
      have ha := (PolyBound.linear 2).le_add pbW x.length
      simp only [PolyBound.eval_linear] at ha; rw [pairWord_length]; omega
    have htle : pbTG.eval (pairWord x w).length ≤ pbPad.eval x.length := by
      have h1 := le_trans (pbTG.eval_mono hxw) (pbTG.le_comp _ x.length)
      have h2 := (pbTG.comp ((PolyBound.linear 2).add pbW)).le_add pbW x.length
      dsimp only [pbPad]; omega
    have he' := evalProg_mono htle he
    exact ⟨w, le_trans hw hpbW_le, by rw [he']; dsimp only; rw [hvb]; simp [hV, hw]⟩
  · rintro ⟨w, _, hok⟩
    cases he : evalProg (pbPad.eval x.length) pG emptyOracle [pairWord x w] with
    | none => rw [he] at hok; cases hok
    | some pr =>
        rcases pr with ⟨v, s⟩; rw [he] at hok; dsimp only at hok
        rcases hdecG (pairWord x w) with ⟨v', s', he', hvb'⟩
        have hveq : v = v' := (evalProg_det he he').1; subst hveq
        rw [hvb'] at hok
        simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq] at hok
        exact ⟨w, hok.2, hok.1⟩

/-! ### Exact Schöning `H_1` Characterization of `≤_T^{SN}`-Completeness for `NP` -/

/-- Every language in `NP` belongs to `Σ_2^P`. -/
theorem inNP_subset_inSigma2 {L : Lang} (hL : InNP L) : InSigma2 L := by
  rcases hL with ⟨V, p, pbT, pbW, hof, hdec, hiff⟩
  have hV' : InP (fun z => V (pairWord (fstWord z) (fstWord (sndWord z)))) :=
    inP_comp_polyFn ⟨p, pbT, hof, hdec⟩ (polyFn_pair polyFn_fst (polyFn_comp polyFn_fst polyFn_snd))
  rcases hV' with ⟨p', pbT', _, hdec'⟩
  refine ⟨fun z => V (pairWord (fstWord z) (fstWord (sndWord z))), p', pbT', pbW, hdec', fun x => ?_⟩
  rw [hiff x]
  constructor
  · rintro ⟨w₁, hw₁, hV1⟩; exact ⟨w₁, hw₁, fun _ _ => by simpa using hV1⟩
  · rintro ⟨w₁, hw₁, hall⟩; exact ⟨w₁, hw₁, by simpa using hall [] (by simp)⟩

/-- Every language in `co-NP` belongs to `Σ_2^P`. -/
theorem inCoNP_subset_inSigma2 {L : Lang} (hL : InCoNP L) : InSigma2 L := by
  rcases hL with ⟨V, p, pbT, pbW, hof, hdec, hiff⟩
  have hV' : InP (fun z => !(V (pairWord (fstWord z) (sndWord (sndWord z))))) :=
    inP_not (inP_comp_polyFn ⟨p, pbT, hof, hdec⟩ (polyFn_pair polyFn_fst (polyFn_comp polyFn_snd polyFn_snd)))
  rcases hV' with ⟨p', pbT', _, hdec'⟩
  refine ⟨fun z => !(V (pairWord (fstWord z) (sndWord (sndWord z)))), p', pbT', pbW, hdec', fun x => ?_⟩
  have hneg : L x = true ↔ ¬ (compLang L x = true) := by simp [compLang]
  rw [hneg, hiff x]
  constructor
  · intro hno; refine ⟨[], by simp, fun w₂ hw₂ => ?_⟩
    simp only [fstWord_pairWord, sndWord_pairWord, Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr fun ht => hno ⟨w₂, hw₂, ht⟩
  · rintro ⟨_, _, hall⟩ ⟨w₂, hw₂, ht⟩
    have h2 := hall w₂ hw₂; simp only [fstWord_pairWord, sndWord_pairWord, ht, Bool.not_true] at h2
    exact Bool.false_ne_true h2

/-- **Schöning `H_1` Characterization of `≤_T^{SN}`-Hardness for `NP`** (Long 1982; Schöning 1983):
An oracle `A` is `≤_T^{SN}`-hard for `NP` iff `univNP ≤_T^{SN} A`, iff `NP ⊆ NP^A ∩ co-NP^A`, iff
`Σ_2^P ⊆ NP^A` (the defining condition of Schöning's high hierarchy `H_1` for `A ∈ NP`). -/
theorem long82_sn_complete_iff_high1 (A : Lang) :
    ((∀ L, InNP L → SNTuringRed L A) ↔ SNTuringRed univNP A) ∧
    (SNTuringRed univNP A ↔ (∀ L, InNP L → InNPOracle A L ∧ InCoNPOracle A L)) ∧
    ((∀ L, InNP L → InNPOracle A L ∧ InCoNPOracle A L) ↔ (∀ L, InSigma2 L → InNPOracle A L)) := by
  have h1 : (∀ L, InNP L → SNTuringRed L A) ↔ SNTuringRed univNP A := by
    constructor
    · intro h; exact h univNP univNP_inNP
    · intro hU L hL
      exact snTuringRed_trans (snTruthTable_imp_snTuring (snBtt_imp_snTruthTable
        (snManyOne_imp_snBtt1 (polyManyOne_imp_snManyOne (univNP_np_complete hL))))) hU
  have h2 : SNTuringRed univNP A ↔ (∀ L, InNP L → InNPOracle A L ∧ InCoNPOracle A L) := by
    rw [← h1]
    exact ⟨fun h L hL => (long82_sn_turing_iff_np_inter_conp_oracle L A).mp (h L hL),
      fun h L hL => (long82_sn_turing_iff_np_inter_conp_oracle L A).mpr (h L hL)⟩
  have h3 : (∀ L, InNP L → InNPOracle A L ∧ InCoNPOracle A L) ↔
      (∀ L, InSigma2 L → InNPOracle A L) := by
    constructor
    · intro hNP L hSig
      rcases hSig with ⟨V, p, pbT, pbW, hdec, hiff⟩
      have hVinP : InP V := ⟨eraseEmptyOracle p, pbT.mul (PolyBound.const 3),
        eraseEmptyOracle_oracleFree p, fun z => by
          rcases hdec z with ⟨v, s, he, hvb⟩
          rcases evalProg_eraseEmptyOracle _ p [z] v s he with ⟨s', _, he'⟩
          have hsle := (evalProg_steps_le_fuel he).2
          have hm := pbT.le_mul (PolyBound.const 3) z.length
          simp only [PolyBound.eval_const] at hm
          exact ⟨v, s', evalProg_mono (by omega) he', hvb⟩⟩
      classical
      let Bad : Lang := fun u =>
        decide (∃ w₂ : Word, w₂.length ≤ pbW.eval (fstWord u).length ∧
          V (pairWord (fstWord u) (pairWord (sndWord u) w₂)) = false)
      have hBadNP : InNP Bad := by
        let V1 : Lang := fun z => decide ((sndWord z).length ≤ pbW.eval (fstWord (fstWord z)).length)
        let V2 : Lang := fun z => !(V (pairWord (fstWord (fstWord z)) (pairWord (sndWord (fstWord z)) (sndWord z))))
        have hV1 : InP V1 := by
          simpa [V1] using inP_comp_polyFn (inP_snd_length_le_polyBound pbW)
            (polyFn_pair (polyFn_comp polyFn_fst polyFn_fst) polyFn_snd)
        have hV2 : InP V2 :=
          inP_not (inP_comp_polyFn hVinP
            (polyFn_pair (polyFn_comp polyFn_fst polyFn_fst)
              (polyFn_pair (polyFn_comp polyFn_snd polyFn_fst) polyFn_snd)))
        rcases inP_and hV1 hV2 with ⟨pB, pbTB, hofB, hdecB⟩
        refine ⟨fun z => V1 z && V2 z, pB, pbTB, pbW, hofB, hdecB, fun u => ?_⟩
        simp only [Bad, decide_eq_true_eq, V1, V2, fstWord_pairWord, sndWord_pairWord,
          Bool.and_eq_true, Bool.not_eq_true']
        constructor
        · rintro ⟨w₂, hw₂, hVf⟩
          exact ⟨w₂, le_trans hw₂ (pbW.eval_mono (fstWord_length_le u)), hw₂, hVf⟩
        · rintro ⟨w₂, _, hw₂, hVf⟩; exact ⟨w₂, hw₂, hVf⟩
      have hGood : InNPOracle A (compLang Bad) := (hNP Bad hBadNP).2
      rcases hGood with ⟨VG, pG, pbTG, pbWG, hdecG, hiffG⟩
      let fW1 : Word → Word := fun z => fstWord (sndWord z)
      let fW2 : Word → Word := fun z => sndWord (sndWord z)
      let fXW1 : Word → Word := fun z => pairWord (fstWord z) (fW1 z)
      have hfW1 : PolyFn fW1 := polyFn_comp polyFn_fst polyFn_snd
      have hfW2 : PolyFn fW2 := polyFn_comp polyFn_snd polyFn_snd
      have hfXW1 : PolyFn fXW1 := polyFn_pair polyFn_fst hfW1
      have hG1 : InPOracle A (fun z => VG (pairWord (fXW1 z) (fW2 z))) :=
        inPOracle_comp_polyFn ⟨pG, pbTG, hdecG⟩ (polyFn_pair hfXW1 hfW2)
      have hG2 : InPOracle A (fun z => decide ((fW1 z).length ≤ pbW.eval (fstWord z).length)) :=
        inP_subset_inPOracle
          (by simpa [fW1] using inP_comp_polyFn (inP_snd_length_le_polyBound pbW) (polyFn_pair polyFn_fst hfW1)) A
      have hG3 : InPOracle A (fun z => decide ((fW2 z).length ≤ pbWG.eval (fXW1 z).length)) :=
        inP_subset_inPOracle
          (by simpa [fW2, fXW1] using inP_comp_polyFn (inP_snd_length_le_polyBound pbWG) (polyFn_pair hfXW1 hfW2)) A
      rcases inPOracle_and (inPOracle_and hG1 hG2) hG3 with ⟨pTot, pbTot, hdecTot⟩
      let pbWit : PolyBound :=
        (pbW.add pbW).add ((pbWG.comp ((PolyBound.linear 2).add pbW)).add (PolyBound.const 2))
      refine ⟨_, pTot, pbTot, pbWit, hdecTot, fun x => ?_⟩
      rw [hiff x]
      constructor
      · rintro ⟨w₁, hw₁, hall⟩
        have hcomp : compLang Bad (pairWord x w₁) = true := by
          simp only [compLang, Bad, fstWord_pairWord, sndWord_pairWord, Bool.not_eq_true',
            decide_eq_false_iff_not, not_exists, not_and]
          intro w₂ hw₂; simp [hall w₂ hw₂]
        rcases (hiffG (pairWord x w₁)).mp hcomp with ⟨w₂, hw₂, hVG⟩
        refine ⟨pairWord w₁ w₂, ?_, ?_⟩
        · have hxw : (pairWord x w₁).length ≤ ((PolyBound.linear 2).add pbW).eval x.length := by
            have ha := (PolyBound.linear 2).le_add pbW x.length
            simp only [PolyBound.eval_linear] at ha; rw [pairWord_length]; omega
          have hw₂' : w₂.length ≤ (pbWG.comp ((PolyBound.linear 2).add pbW)).eval x.length :=
            le_trans hw₂ (le_trans (pbWG.eval_mono hxw) (pbWG.le_comp _ _))
          have h1 := pbW.le_add pbW x.length
          have h2 := (pbWG.comp ((PolyBound.linear 2).add pbW)).le_add (PolyBound.const 2) x.length
          have h3 := (pbW.add pbW).le_add
            ((pbWG.comp ((PolyBound.linear 2).add pbW)).add (PolyBound.const 2)) x.length
          simp only [PolyBound.eval_const] at h2; rw [pairWord_length]; dsimp only [pbWit]; omega
        · simp only [fXW1, fW1, fW2, fstWord_pairWord, sndWord_pairWord, hVG, hw₁, hw₂,
            decide_true, Bool.and_self]
      · rintro ⟨w, _, hok⟩
        simp only [fXW1, fW1, fW2, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
          decide_eq_true_eq] at hok
        rcases hok with ⟨⟨hVG, hw₁⟩, hw₂⟩
        have hcomp : compLang Bad (pairWord x (fstWord w)) = true :=
          (hiffG _).mpr ⟨sndWord w, hw₂, hVG⟩
        simp only [compLang, Bad, fstWord_pairWord, sndWord_pairWord, Bool.not_eq_true',
          decide_eq_false_iff_not, not_exists, not_and] at hcomp
        refine ⟨fstWord w, hw₁, fun w₂ hw₂' => ?_⟩
        exact Bool.eq_true_of_not_eq_false (hcomp w₂ hw₂')
    · intro hSig L hL
      exact ⟨hSig L (inNP_subset_inSigma2 hL),
        hSig (compLang L) (inCoNP_subset_inSigma2 (by simpa [InCoNP, compLang_compLang] using hL))⟩
  exact ⟨h1, h2, h3⟩

/-- If an `NP ∩ co-NP` set `A` is `≤_T^{SN}`-hard for `NP`, then `NP = co-NP` and `Σ_2^P ⊆ NP`
(Long 1982). -/
theorem long82_sn_complete_in_np_inter_conp_collapse {A : Lang}
    (hAnp : InNP A) (hAconp : InCoNP A) (hHard : ∀ L, InNP L → SNTuringRed L A) :
    (∀ L, InNP L ↔ InCoNP L) ∧ (∀ L, InSigma2 L → InNP L) := by
  have hA1 : InNPOracle emptyOracle A := (inNP_iff_inNPOracle_empty A).mp hAnp
  have hA2 : InCoNPOracle emptyOracle A := (inCoNP_iff_inCoNPOracle_empty A).mp hAconp
  have hSig : ∀ L, InSigma2 L → InNP L := fun L hL => by
    have hLA : InNPOracle A L :=
      ((long82_sn_complete_iff_high1 A).2.2.mp
        ((long82_sn_complete_iff_high1 A).2.1.mp ((long82_sn_complete_iff_high1 A).1.mp hHard))) L hL
    exact (inNP_iff_inNPOracle_empty L).mpr (inNPOracle_trans_of_sn hLA hA1 hA2)
  have hNPco : ∀ L, InNP L ↔ InCoNP L := fun L => by
    constructor
    · intro hL; exact (np_inter_conp_closed_snTuring (hHard L hL) hAnp hAconp).2
    · intro hco; exact hSig L (inCoNP_subset_inSigma2 hco)
  exact ⟨hNPco, hSig⟩

/-- **Flagship Theorem 2 (`long82_collapse_equivalences`)**: bundles all exact structural collapse
criteria of Long (1982). -/
theorem long82_collapse_equivalences :
    (((∀ A B, SNTuringRed A B → InNP B → InNP A) ↔
        (∀ A B, PolyBttRed 1 A B → InNP B → InNP A)) ∧
      ((∀ A B, PolyBttRed 1 A B → InNP B → InNP A) ↔ (∀ L, InNP L ↔ InCoNP L))) ∧
    (((∀ A, SNTuringRed A emptyOracle ↔ InNP A) ↔ (∀ L, InNP L ↔ InCoNP L)) ∧
      ((∀ A B, SNTuringRed A B ↔ InNPOracle B A) ↔
        (∀ B L, InNPOracle B L ↔ InCoNPOracle B L))) ∧
    ((∀ L, InNP L → InP L) → (∀ A B, SNManyOneRed A B ↔ PolyManyOneRed A B)) ∧
    (∀ A, InNP A → InCoNP A → (∀ L, InNP L → SNTuringRed L A) →
      (∀ L, InNP L ↔ InCoNP L) ∧ (∀ L, InSigma2 L → InNP L)) :=
  ⟨long82_np_closed_sn_turing_iff_np_eq_conp, long82_sn_turing_eq_np_oracle_iff_np_eq_conp,
    long82_p_eq_np_collapses_sn_manyOne, fun _ => long82_sn_complete_in_np_inter_conp_collapse⟩

end PNP.Long82CollapseAndCompletenessCore
