/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.SM73NonElementaryYardstickCore

/-!
# Stockmeyer–Meyer 1973 Computation-Trace Reduction, Theorem 2 (`NP`), and Polish Emitters
This module develops three core components of L. J. Stockmeyer and A. R. Meyer, *Word problems
requiring exponential time (Preliminary Report)*, 5th ACM STOC, pp. 1–9 (1973),
`doi:10.1145/800125.804029`:
1. **Polish Decision Languages & Exact `Tower(k)`-Space Reduction (`nonAcceptingCompRegexFive_univ_iff`):**
   Defines `SFRegexUniversalityLang`, `SFRegexEquivLang`, `ERegExpUniversalityLang`, and
   `ERegExpEquivLang`, and proves that `nonAcceptingCompRegexFive M x k'` has polynomial AST
   size, linear negation depth `≤ 12 * (k' + 1) + 35`, and is universal over `FiveSym*` iff
   `M` does not accept `x` within space `tower (k' + 1) (max 1 x.length)`.
2. **Theorem 2 (`FinRegex` Inequivalence `NP`-Completeness), Automata Bounds, & Witnesses:**
   Proves the `≤ max e₁.size e₂.size` witness bound for finite `{∪, ·}` inequivalence, the
   polynomial-size `3-SAT → FinRegex` reduction (`sm73_finite_regex_inequiv_np_complete`),
   `2 ^ (2 * e.size)` subset-DFA determinization for `PlainRegex`, `tower (e.negDepth + 1) (2 * e.size)`
   iterated-powerset DFA compilation for `SFRegex`, and concrete verified `k = 0, 1, 2, 3`
   yardstick and `3-SAT` gadget witnesses.
3. **Structural Polish Emission Programs (`EmitProg` & `emitCompRegex_eval_eq`):**
   Builds the symbolic Polish emission representation of `nonAcceptingCompRegexFive` with
   quadratic output-length bounds, consumed by the `SM73TM` diagonalizer in
   `PNP.WordProblemsStockmeyerMeyer73Atlas`.
**Prior Art & Distinction.** Language-theoretic star-free definitions in Lean (`cslib-frontier`
`Computability/Languages/StarFree.lean` and `WordMSO/StarFree.lean`) and Mathlib's
`Computability.RegularExpressions` / `DFA` / `NFA` formalize Kleene and Schützenberger-style
foundations rather than Stockmeyer–Meyer's iterated ruler succinctness or `Tower(k)`-space
lower bounds; Coq `reglang` and Isabelle AFP cover decidability and Kleene algebra rather than
non-elementary complementation complexity. Stockmeyer–Meyer 1973 (`{∪, ·, ¬}`, non-elementary)
is also distinct from Meyer–Stockmeyer 1972 (`{∪, ·, *, ²}` squaring, `EXPSPACE`-complete).
-/
namespace PNP.SM73NonElementaryLowerBoundTheorem
open PNP.SM73ExtendedRegexCore
open PNP.SM73NonElementaryYardstickCore
/-- Prefix-free Polish binary encoding of `ERegExp FiveSym` extending `encodeSFRegex` identically on the star-free
  fragment (`[true, true, false]` for `star`, `[true, true, true]` for `inter`). -/
def encodeERegExp : ERegExp FiveSym → List Bool
  | .empty => [false, false, false]
  | .epsilon => [false, false, true]
  | .char a => [false, true, false] ++ encodeFiveSym a
  | .union e₁ e₂ => [false, true, true] ++ encodeERegExp e₁ ++ encodeERegExp e₂
  | .concat e₁ e₂ => [true, false, false] ++ encodeERegExp e₁ ++ encodeERegExp e₂
  | .compl e => [true, false, true] ++ encodeERegExp e
  | .star e => [true, true, false] ++ encodeERegExp e
  | .inter e₁ e₂ => [true, true, true] ++ encodeERegExp e₁ ++ encodeERegExp e₂
/-- `encodeERegExp` agrees bit-for-bit with `encodeSFRegex` under `SFRegex.toER`. -/
@[simp] theorem encodeERegExp_toER (e : SFRegex FiveSym) : encodeERegExp e.toER = encodeSFRegex e := by
  induction e with
  | empty | epsilon | char _ => rfl
  | union _ _ ih₁ ih₂ => simp [SFRegex.toER, encodeERegExp, encodeSFRegex, ih₁, ih₂]
  | concat _ _ ih₁ ih₂ => simp [SFRegex.toER, encodeERegExp, encodeSFRegex, ih₁, ih₂]
  | compl _ ih => simp [SFRegex.toER, encodeERegExp, encodeSFRegex, ih]
/-- Fuel-bounded Polish decoder for `ERegExp FiveSym`. -/
def decodeERegExpAux : ℕ → List Bool → Option (ERegExp FiveSym × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: false :: rest => some (.empty, rest)
  | _ + 1, false :: false :: true :: rest => some (.epsilon, rest)
  | _ + 1, false :: true :: false :: rest =>
      match decodeFiveSym rest with
      | some (a, r1) => some (.char a, r1)
      | none => none
  | fuel + 1, false :: true :: true :: rest =>
      match decodeERegExpAux fuel rest with
      | some (e₁, r1) =>
          match decodeERegExpAux fuel r1 with
          | some (e₂, r2) => some (.union e₁ e₂, r2)
          | none => none
      | none => none
  | fuel + 1, true :: false :: false :: rest =>
      match decodeERegExpAux fuel rest with
      | some (e₁, r1) =>
          match decodeERegExpAux fuel r1 with
          | some (e₂, r2) => some (.concat e₁ e₂, r2)
          | none => none
      | none => none
  | fuel + 1, true :: false :: true :: rest =>
      match decodeERegExpAux fuel rest with
      | some (e, r1) => some (.compl e, r1)
      | none => none
  | fuel + 1, true :: true :: false :: rest =>
      match decodeERegExpAux fuel rest with
      | some (e, r1) => some (.star e, r1)
      | none => none
  | fuel + 1, true :: true :: true :: rest =>
      match decodeERegExpAux fuel rest with
      | some (e₁, r1) =>
          match decodeERegExpAux fuel r1 with
          | some (e₂, r2) => some (.inter e₁ e₂, r2)
          | none => none
      | none => none
  | _, _ => none
/-- Round-trip prefix-free decoding for `encodeERegExp`. -/
theorem decodeERegExpAux_encode_append (e : ERegExp FiveSym) : ∀ {fuel : ℕ}, e.erSize ≤ fuel → ∀ rest : List Bool,
      decodeERegExpAux fuel (encodeERegExp e ++ rest) = some (e, rest) := by
  induction e with
  | empty => intro fuel hf _; cases fuel with | zero => simp [ERegExp.erSize] at hf | succ _ => rfl
  | epsilon => intro fuel hf _; cases fuel with | zero => simp [ERegExp.erSize] at hf | succ _ => rfl
  | char _ =>
    intro fuel hf _; cases fuel with
    | zero => simp [ERegExp.erSize] at hf
    | succ _ => simp [encodeERegExp, decodeERegExpAux]
  | union e₁ e₂ ih₁ ih₂ =>
    intro fuel hf rest; cases fuel with
    | zero => simp [ERegExp.erSize] at hf
    | succ _ =>
      simp only [ERegExp.erSize] at hf
      have heq : encodeERegExp (.union e₁ e₂) ++ rest =
          false :: true :: true :: (encodeERegExp e₁ ++ (encodeERegExp e₂ ++ rest)) := by
        simp [encodeERegExp, List.append_assoc]
      rw [heq, decodeERegExpAux, ih₁ (by omega) (encodeERegExp e₂ ++ rest)]; dsimp only; rw [ih₂ (by omega) rest]
  | concat e₁ e₂ ih₁ ih₂ =>
    intro fuel hf rest; cases fuel with
    | zero => simp [ERegExp.erSize] at hf
    | succ _ =>
      simp only [ERegExp.erSize] at hf
      have heq : encodeERegExp (.concat e₁ e₂) ++ rest =
          true :: false :: false :: (encodeERegExp e₁ ++ (encodeERegExp e₂ ++ rest)) := by
        simp [encodeERegExp, List.append_assoc]
      rw [heq, decodeERegExpAux, ih₁ (by omega) (encodeERegExp e₂ ++ rest)]; dsimp only; rw [ih₂ (by omega) rest]
  | star e ih =>
    intro fuel hf rest; cases fuel with
    | zero => simp [ERegExp.erSize] at hf
    | succ _ =>
      simp only [ERegExp.erSize] at hf
      have heq : encodeERegExp (.star e) ++ rest = true :: true :: false :: (encodeERegExp e ++ rest) := rfl
      rw [heq, decodeERegExpAux, ih (by omega) rest]
  | inter e₁ e₂ ih₁ ih₂ =>
    intro fuel hf rest; cases fuel with
    | zero => simp [ERegExp.erSize] at hf
    | succ _ =>
      simp only [ERegExp.erSize] at hf
      have heq : encodeERegExp (.inter e₁ e₂) ++ rest =
          true :: true :: true :: (encodeERegExp e₁ ++ (encodeERegExp e₂ ++ rest)) := by
        simp [encodeERegExp, List.append_assoc]
      rw [heq, decodeERegExpAux, ih₁ (by omega) (encodeERegExp e₂ ++ rest)]; dsimp only; rw [ih₂ (by omega) rest]
  | compl e ih =>
    intro fuel hf rest; cases fuel with
    | zero => simp [ERegExp.erSize] at hf
    | succ _ =>
      simp only [ERegExp.erSize] at hf
      have heq : encodeERegExp (.compl e) ++ rest = true :: false :: true :: (encodeERegExp e ++ rest) := rfl
      rw [heq, decodeERegExpAux, ih (by omega) rest]
/-- Linear bit-length lower bound `3 * e.erSize ≤ (encodeERegExp e).length`. -/
theorem encodeERegExp_length_ge (e : ERegExp FiveSym) : 3 * e.erSize ≤ (encodeERegExp e).length := by
  induction e with
  | empty | epsilon => simp [encodeERegExp, ERegExp.erSize]
  | char a => cases a <;> simp [encodeERegExp, encodeFiveSym, ERegExp.erSize]
  | union _ _ ih₁ ih₂ | concat _ _ ih₁ ih₂ | inter _ _ ih₁ ih₂ =>
    simp only [encodeERegExp, ERegExp.erSize, List.length_append, List.length_cons, List.length_nil]; omega
  | star _ ih | compl _ ih =>
    simp only [encodeERegExp, ERegExp.erSize, List.length_append, List.length_cons, List.length_nil]; omega
/-- Complete binary decoder for `ERegExp FiveSym`. -/
def decodeERegExp (bs : List Bool) : Option (ERegExp FiveSym) :=
  match decodeERegExpAux bs.length bs with
  | some (e, []) => some e
  | _ => none
/-- `decodeERegExp (encodeERegExp e) = some e`. -/
@[simp] theorem decodeERegExp_encode (e : ERegExp FiveSym) : decodeERegExp (encodeERegExp e) = some e := by
  have hb := encodeERegExp_length_ge e
  have haux := decodeERegExpAux_encode_append e (fuel := (encodeERegExp e).length) (by omega) []
  rw [List.append_nil] at haux; simp [decodeERegExp, haux]
/-- Complete binary decoder for pairs `(e₁, e₂)` of `ERegExp FiveSym`. -/
def decodeERegExpPair (bs : List Bool) : Option (ERegExp FiveSym × ERegExp FiveSym) :=
  match decodeERegExpAux bs.length bs with
  | some (e₁, r1) =>
      match decodeERegExpAux bs.length r1 with
      | some (e₂, []) => some (e₁, e₂)
      | _ => none
  | _ => none
/-- Round-trip decoding of concatenated `ERegExp` pairs. -/
@[simp] theorem decodeERegExpPair_encode (e₁ e₂ : ERegExp FiveSym) :
    decodeERegExpPair (encodeERegExp e₁ ++ encodeERegExp e₂) = some (e₁, e₂) := by
  have hb1 := encodeERegExp_length_ge e₁; have hb2 := encodeERegExp_length_ge e₂
  have hlen1 : e₁.erSize ≤ (encodeERegExp e₁ ++ encodeERegExp e₂).length := by simp; omega
  have hlen2 : e₂.erSize ≤ (encodeERegExp e₁ ++ encodeERegExp e₂).length := by simp; omega
  have h1 := decodeERegExpAux_encode_append e₁ hlen1 (encodeERegExp e₂)
  have h2 := decodeERegExpAux_encode_append e₂ hlen2 []; rw [List.append_nil] at h2; unfold decodeERegExpPair
  rw [h1]; dsimp only; rw [h2]
/-- Binary decision language of Star-Free Regular Expression Universality (`L(E) = Σ^*`). -/
def SFRegexUniversalityLang : Set (List Bool) :=
  { bs | ∃ e : SFRegex FiveSym, decodeSFRegex bs = some e ∧ SFRegexUniversality e }
/-- Binary decision language of Star-Free Regular Expression Equivalence (`L(E₁) = L(E₂)`). -/
def SFRegexEquivLang : Set (List Bool) :=
  { bs | ∃ p : SFRegex FiveSym × SFRegex FiveSym, decodeSFRegexPair bs = some p ∧ p.1.lang = p.2.lang }
/-- Binary decision language of Extended Regular Expression Universality (`L(E) = Σ^*`). -/
def ERegExpUniversalityLang : Set (List Bool) :=
  { bs | ∃ e : ERegExp FiveSym, decodeERegExp bs = some e ∧ e.lang = Set.univ }
/-- Binary decision language of Extended Regular Expression Equivalence (`L(E₁) = L(E₂)`). -/
def ERegExpEquivLang : Set (List Bool) :=
  { bs | ∃ p : ERegExp FiveSym × ERegExp FiveSym, decodeERegExpPair bs = some p ∧ p.1.lang = p.2.lang }
/-- Membership in `SFRegexUniversalityLang` on `encodeSFRegex e`. -/
@[simp] theorem encode_mem_SFRegexUniversalityLang (e : SFRegex FiveSym) :
    encodeSFRegex e ∈ SFRegexUniversalityLang ↔ SFRegexUniversality e := by
  simp [SFRegexUniversalityLang]
/-- Membership in `SFRegexEquivLang` on `encodeSFRegex e₁ ++ encodeSFRegex e₂`. -/
@[simp] theorem encode_mem_SFRegexEquivLang (e₁ e₂ : SFRegex FiveSym) :
    encodeSFRegex e₁ ++ encodeSFRegex e₂ ∈ SFRegexEquivLang ↔ e₁.lang = e₂.lang := by
  simp [SFRegexEquivLang]
/-- Membership in `ERegExpUniversalityLang` on `encodeSFRegex e` agrees with `SFRegexUniversality e`. -/
@[simp] theorem encodeSF_mem_ERegExpUniversalityLang (e : SFRegex FiveSym) :
    encodeSFRegex e ∈ ERegExpUniversalityLang ↔ SFRegexUniversality e := by
  rw [← encodeERegExp_toER e]
  simp [-encodeERegExp_toER, ERegExpUniversalityLang, (SFRegex.toER_spec e).1, SFRegexUniversality]
/-- Membership in `ERegExpEquivLang` on `encodeSFRegex e₁ ++ encodeSFRegex e₂` agrees with `e₁.lang = e₂.lang`. -/
@[simp] theorem encodeSF_mem_ERegExpEquivLang (e₁ e₂ : SFRegex FiveSym) :
    encodeSFRegex e₁ ++ encodeSFRegex e₂ ∈ ERegExpEquivLang ↔ e₁.lang = e₂.lang := by
  rw [← encodeERegExp_toER e₁, ← encodeERegExp_toER e₂]
  simp [-encodeERegExp_toER, ERegExpEquivLang, (SFRegex.toER_spec e₁).1, (SFRegex.toER_spec e₂).1]

/-! ### Section 1: Polynomial Size, Linear Negation Depth, and Exact Universality of `nonAcceptingCompRegexFive` -/
private theorem cell_metrics (M : SM73TM) (K : ℕ) (c : TapeCell M) :
    (cellRegex M K c).size ≤ 2 * wCell M + 2 ∧ (cellRegex M K c).negDepth = 0 ∧
    (notCellRegex M K c).size ≤ 6 * wCell M + 10 ∧ (notCellRegex M K c).negDepth ≤ 3 ∧
    (noHeadRegex M K).size ≤ 2 * wCell M + 16 ∧ (noHeadRegex M K).negDepth = 0 := by
  have h1 := SFRegex.exactWord_size_le (cellToBits M K c); rw [cellToBits_length] at h1
  have h2 := bitsLen_size_le K (wCell M); have h3 := SFRegex.exactWord_size_le (natBits K (stateWidth M) 0)
  rw [natBits_length] at h3; have h4 := bitsLen_size_le K 3
  refine ⟨by simp only [cellRegex]; omega, SFRegex.exactWord_negDepth _, ?_, ?_, ?_, ?_⟩
  · simp only [notCellRegex, cellRegex, SFRegex.sfInter_size, SFRegex.size]; omega
  · simp only [notCellRegex, SFRegex.sfInter_negDepth, SFRegex.negDepth, bitsLen_negDepth,
      cellRegex, SFRegex.exactWord_negDepth]; omega
  · simp only [noHeadRegex, SFRegex.size, wCell]; omega
  · simp [noHeadRegex, SFRegex.negDepth, SFRegex.exactWord_negDepth, bitsLen_negDepth]
private theorem sum_map_const_finRange (n c : ℕ) : ((List.finRange n).map (fun _ => c)).sum = n * c := by
  rw [List.map_const', List.sum_replicate, List.length_finRange]; rfl
private theorem badCellRegex_metrics (M : SM73TM) (K : ℕ) :
    (badCellRegex M K).size ≤ 8 * (M.numStates + 1) * (2 * wCell M + 3) + 2 ∧
    (badCellRegex M K).negDepth ≤ 1 := by
  have hlen : (allCellsList M).length = 8 * (M.numStates + 1) := by
    simp only [allCellsList, SM73TapeSym.all, List.length_flatMap, List.map_cons, List.map_map,
      List.sum_cons, List.length_map, List.length_cons, List.length_nil]
    have hsum : (List.map (fun _ => 8) (List.finRange M.numStates)).sum = M.numStates * 8 :=
      sum_map_const_finRange M.numStates 8
    simpa [Function.comp_def, hsum] using (by omega : 8 + M.numStates * 8 = 8 * (M.numStates + 1))
  have hmem : ∀ e ∈ (allCellsList M).map (cellRegex M K), e.size ≤ 2 * wCell M + 2 := fun e he => by
    rcases List.mem_map.mp he with ⟨c, _, rfl⟩; exact (cell_metrics M K c).1
  have hu := SFRegex.unionList_size_le hmem; rw [List.length_map, hlen] at hu
  have hnd : (SFRegex.unionList ((allCellsList M).map (cellRegex M K))).negDepth ≤ 0 :=
    SFRegex.unionList_negDepth_le fun e he => by
      rcases List.mem_map.mp he with ⟨c, _, rfl⟩; simp [(cell_metrics M K c).2.1]
  exact ⟨by simp only [badCellRegex, SFRegex.size]; nlinarith, by simp only [badCellRegex, SFRegex.negDepth]; omega⟩
private theorem compLeftWrap_metrics (k' w : ℕ) {r0 r1 rN : SFRegex (SM73Alpha (k' + 3))}
    (h0 : r0.size ≤ 6 * w + 20 ∧ r0.negDepth ≤ 3) (h1 : r1.size ≤ 6 * w + 20 ∧ r1.negDepth ≤ 3)
    (h2 : rN.size ≤ 6 * w + 20 ∧ rN.negDepth ≤ 3) :
    (compLeftWrap k' r0 r1 rN).size ≤ 12 * (k' + 3) + 18 * w + 160 ∧
    (compLeftWrap k' r0 r1 rN).negDepth ≤ 3 := by
  have hsig := SFRegex.sigmaStar_metrics (α := SM73Alpha (k' + 3))
  have hno0 := noMarkGe_size_le (k' + 3) (k' + 1); have hno1 := noMarkGe_size_le (k' + 3) (k' + 2)
  have hn0d := noMarkGe_negDepth_le (k' + 3) (k' + 1); have hn1d := noMarkGe_negDepth_le (k' + 3) (k' + 2)
  exact ⟨by simp only [compLeftWrap, SFRegex.size, hsig.1]; omega,
    by simp only [compLeftWrap, SFRegex.negDepth, hsig.2]; omega⟩
private theorem compRightWrap_metrics (k' w : ℕ) {rL rM rN : SFRegex (SM73Alpha (k' + 3))}
    (h0 : rL.size ≤ 6 * w + 20 ∧ rL.negDepth ≤ 3) (h1 : rM.size ≤ 6 * w + 20 ∧ rM.negDepth ≤ 3)
    (h2 : rN.size ≤ 6 * w + 20 ∧ rN.negDepth ≤ 3) :
    (compRightWrap k' rL rM rN).size ≤ 12 * (k' + 3) + 18 * w + 160 ∧
    (compRightWrap k' rL rM rN).negDepth ≤ 3 := by
  have hsig := SFRegex.sigmaStar_metrics (α := SM73Alpha (k' + 3))
  have hno0 := noMarkGe_size_le (k' + 3) (k' + 1); have hno1 := noMarkGe_size_le (k' + 3) (k' + 2)
  have hn0d := noMarkGe_negDepth_le (k' + 3) (k' + 1); have hn1d := noMarkGe_negDepth_le (k' + 3) (k' + 2)
  exact ⟨by simp only [compRightWrap, SFRegex.size, hsig.1]; omega,
    by simp only [compRightWrap, SFRegex.negDepth, hsig.2]; omega⟩
private theorem compSide_metrics (k' w : ℕ) {rM rR rN : SFRegex (SM73Alpha (k' + 3))}
    (h0 : rM.size ≤ 6 * w + 20 ∧ rM.negDepth ≤ 3) (h1 : rR.size ≤ 6 * w + 20 ∧ rR.negDepth ≤ 3)
    (h2 : rN.size ≤ 6 * w + 20 ∧ rN.negDepth ≤ 3) :
    (compSide k' rM rR rN).size ≤ 12 * (k' + 3) + 18 * w + 140 ∧
    (compSide k' rM rR rN).negDepth ≤ 3 := by
  have hno0 := noMarkGe_size_le (k' + 3) (k' + 1); have hno1 := noMarkGe_size_le (k' + 3) (k' + 2)
  have hn0d := noMarkGe_negDepth_le (k' + 3) (k' + 1); have hn1d := noMarkGe_negDepth_le (k' + 3) (k' + 2)
  exact ⟨by simp only [compSide, SFRegex.size]; omega, by simp only [compSide, SFRegex.negDepth]; omega⟩
private theorem nat_intWrap_arith (Q w k' m dS uS rL bW n0 n1 : ℕ)
    (hdS : dS ≤ 400 * m ^ 2 + 40 * m * (k' + 3) + 30 * k' * (k' + 3) + 450 * k' + 400)
    (huS : uS ≤ 64 * (Q + 1) * (12 * (k' + 3) + 18 * w + 141) + 1)
    (hrL : rL ≤ 6 * w + 20) (hbW : bW ≤ 4 * w + 1)
    (hn0 : n0 ≤ 2 * (k' + 3) + 9) (hn1 : n1 ≤ 2 * (k' + 3) + 9) :
    dS + bW + uS + rL + n0 + 2 * n1 + 40 ≤
      6400 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) + 6400 := by
  have hS_sq : k' + m + 4 ≤ (k' + m + 4) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h16 : 16 ≤ (k' + m + 4) ^ 2 := by
    have h4 : 4 ≤ k' + m + 4 := by omega
    rw [Nat.pow_two]; exact le_trans (by decide : 16 ≤ 4 * 4) (Nat.mul_le_mul h4 h4)
  have hP_ge_S : (k' + m + 4) ^ 2 ≤ (k' + 2) ^ 2 * (k' + m + 4) ^ 2 := by
    rw [Nat.pow_two (k' + 2)]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hM_ge_P : (k' + 2) ^ 2 * (k' + m + 4) ^ 2 ≤
      (Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos Q) (Nat.succ_pos w))
  have hm_sq : m ^ 2 ≤ (k' + m + 4) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hmK : m * (k' + 3) ≤ (k' + m + 4) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hkK : k' * (k' + 3) ≤ (k' + m + 4) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) (by omega)
  have hdS' : dS ≤ 920 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) + 400 := by
    have h1a : 40 * m * (k' + 3) = 40 * (m * (k' + 3)) := Nat.mul_assoc _ _ _
    have h1b : 30 * k' * (k' + 3) = 30 * (k' * (k' + 3)) := Nat.mul_assoc _ _ _
    have h1 : dS ≤ 920 * (k' + m + 4) ^ 2 + 400 := by omega
    have h2 : (k' + m + 4) ^ 2 ≤ (Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) :=
      le_trans hP_ge_S hM_ge_P
    omega
  have hlin1 : 12 * (k' + 3) + 18 * w + 141 ≤ 30 * (w + 1) * (k' + m + 4) ^ 2 := by
    have h1 : 18 * w ≤ 30 * w * (k' + m + 4) ^ 2 :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have h2 : 30 * (w + 1) * (k' + m + 4) ^ 2 =
        30 * w * (k' + m + 4) ^ 2 + 30 * (k' + m + 4) ^ 2 := by ring
    omega
  have huS' : uS ≤ 1920 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) + 1 := by
    have h1 : 64 * (Q + 1) * (12 * (k' + 3) + 18 * w + 141) ≤
        1920 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) :=
      calc 64 * (Q + 1) * (12 * (k' + 3) + 18 * w + 141)
          ≤ 64 * (Q + 1) * (30 * (w + 1) * (k' + m + 4) ^ 2) := Nat.mul_le_mul_left _ hlin1
        _ = 1920 * ((Q + 1) * (w + 1) * (k' + m + 4) ^ 2) := by ring
        _ ≤ 1920 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) :=
          Nat.mul_le_mul_left 1920 (Nat.mul_le_mul_left _ hP_ge_S)
    omega
  have hbase : k' + 3 + w ≤ (Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) := by
    have h1 : w ≤ w * (k' + m + 4) ^ 2 := Nat.le_mul_of_pos_right w (by omega)
    have h2 : (w + 1) * (k' + m + 4) ^ 2 = w * (k' + m + 4) ^ 2 + (k' + m + 4) ^ 2 := by ring
    have h3 : k' + 3 + w ≤ (w + 1) * (k' + m + 4) ^ 2 := by omega
    exact le_trans h3 (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)) hP_ge_S)
  omega
private theorem compIntWrap_metrics (M : SM73TM) (m k' : ℕ) {rL : SFRegex (SM73Alpha (k' + 3))}
    {sides : List (SFRegex (SM73Alpha (k' + 3)))}
    (hrL : rL.size ≤ 6 * wCell M + 20 ∧ rL.negDepth ≤ 3)
    (hsl : sides.length ≤ 64 * (M.numStates + 1))
    (hsm : ∀ s ∈ sides, s.size ≤ 12 * (k' + 3) + 18 * wCell M + 140 ∧ s.negDepth ≤ 3) :
    (compIntWrap M m k' rL sides).size ≤
      6400 * ((M.numStates + 1) * (wCell M + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) + 6400 ∧
    (compIntWrap M m k' rL sides).negDepth ≤ 4 * (k' + 1) + 10 := by
  have hsig := SFRegex.sigmaStar_metrics (α := SM73Alpha (k' + 3))
  have hno0 := noMarkGe_size_le (k' + 3) (k' + 1); have hno1 := noMarkGe_size_le (k' + 3) (k' + 2)
  have hn0d := noMarkGe_negDepth_le (k' + 3) (k' + 1); have hn1d := noMarkGe_negDepth_le (k' + 3) (k' + 2)
  have hbw := bitsLen_size_le (k' + 3) (wCell M); have hds := Diff_size_le (k' + 3) m k' (by omega)
  have hdd := Diff_negDepth_le (k' + 3) m k' (by omega)
  have hu1 := SFRegex.unionList_size_le (fun s hs => (hsm s hs).1)
  have hu2 := SFRegex.unionList_negDepth_le (fun s hs => (hsm s hs).2)
  have huS : (SFRegex.unionList sides).size ≤
      64 * (M.numStates + 1) * (12 * (k' + 3) + 18 * wCell M + 141) + 1 := by
    have hmul := Nat.mul_le_mul_right (12 * (k' + 3) + 18 * wCell M + 141) hsl
    have hu1' : (SFRegex.unionList sides).size ≤
        sides.length * (12 * (k' + 3) + 18 * wCell M + 141) + 1 := by simpa only [Nat.add_assoc] using hu1
    exact le_trans hu1' (Nat.add_le_add_right hmul 1)
  refine ⟨?_, ?_⟩
  · have hA := nat_intWrap_arith M.numStates (wCell M) k' m
      (Diff (k' + 3) m k' (by omega)).size (SFRegex.unionList sides).size rL.size
      (bitsLen (k' + 3) (wCell M)).size (noMarkGe (k' + 3) (k' + 1)).size (noMarkGe (k' + 3) (k' + 2)).size
      hds huS hrL.1 hbw hno0 hno1
    have hle : (compIntWrap M m k' rL sides).size ≤
        (Diff (k' + 3) m k' (by omega)).size + (bitsLen (k' + 3) (wCell M)).size +
        (SFRegex.unionList sides).size + rL.size + (noMarkGe (k' + 3) (k' + 1)).size +
        2 * (noMarkGe (k' + 3) (k' + 2)).size + 40 := by
      simp only [compIntWrap, SFRegex.size, SFRegex.sfInter_size, Same, hsig.1]; omega
    exact le_trans hle hA
  · simp only [compIntWrap, SFRegex.negDepth, SFRegex.sfInter_negDepth, Same, hsig.2, bitsLen_negDepth]; omega
/-- Explicit polynomial AST size bound for `nonAcceptingCompRegexWith M x k'`. -/
def compRegexPolyBound (numStates m k' : ℕ) : ℕ :=
  3000000 * ((numStates + 1) * (Nat.log 2 (numStates + 1) + 5) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) *
    (numStates + m + 2) + 3000000
private theorem nat_badRow_arith (Q w k' m bf n1 bc : ℕ)
    (hbf : bf ≤ 4000 * (k' + 1 + 1) ^ 2 * (k' + 3 + m + 1) ^ 2 + 80 * (m + 1) * (w + 1) + 2 * bc + 4000)
    (hn1 : n1 ≤ 2 * (k' + 3) + 9) (hbc : bc ≤ 8 * (Q + 1) * (2 * w + 3) + 2) :
    bf + n1 + 20 ≤ 6400 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) + 6400 := by
  have hS_sq : k' + m + 4 ≤ (k' + m + 4) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hP_pos : 1 ≤ (k' + 2) ^ 2 * (k' + m + 4) ^ 2 := by
    rw [Nat.pow_two, Nat.pow_two]
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
  have hP_ge_S : (k' + m + 4) ^ 2 ≤ (k' + 2) ^ 2 * (k' + m + 4) ^ 2 := by
    rw [Nat.pow_two (k' + 2)]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hM_ge_P : (k' + 2) ^ 2 * (k' + m + 4) ^ 2 ≤
      (Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos Q) (Nat.succ_pos w))
  have hM_ge_QW : (Q + 1) * (w + 1) ≤ (Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) :=
    Nat.le_mul_of_pos_right _ hP_pos
  have hm_sq : (m + 1) * (w + 1) ≤ (Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) := by
    rw [Nat.mul_comm (m + 1)]
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q)) (le_trans (by omega) hP_ge_S)
  have hbc' : bc ≤ 24 * ((Q + 1) * (w + 1)) + 2 := by
    have h1 : 8 * (Q + 1) * (2 * w + 3) ≤ 24 * ((Q + 1) * (w + 1)) :=
      calc 8 * (Q + 1) * (2 * w + 3) ≤ 8 * (Q + 1) * (3 * (w + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 24 * ((Q + 1) * (w + 1)) := by ring
    omega
  have hbf_eq : 4000 * (k' + 1 + 1) ^ 2 * (k' + 3 + m + 1) ^ 2 =
      4000 * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) := by
    rw [show k' + 1 + 1 = k' + 2 by omega, show k' + 3 + m + 1 = k' + m + 4 by omega, Nat.mul_assoc]
  have h80 : 80 * (m + 1) * (w + 1) = 80 * ((m + 1) * (w + 1)) := Nat.mul_assoc _ _ _; rw [hbf_eq, h80] at hbf; omega
private theorem nat_init_arith (Q w k' m idx pw nc nm : ℕ) (hi : idx ≤ m) (hpw : pw ≤ idx * (2 * (k' + 3) + 12) + 1)
    (hnc : nc ≤ 6 * w + 10) (hnm : nm ≤ 2 * (k' + 3) + 9) :
    pw + nc + 2 * nm + 20 ≤ 6400 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) + 6400 := by
  have hS_sq : k' + m + 4 ≤ (k' + m + 4) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hP_ge_S : (k' + m + 4) ^ 2 ≤ (k' + 2) ^ 2 * (k' + m + 4) ^ 2 := by
    rw [Nat.pow_two (k' + 2)]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have hM_ge_P : (k' + 2) ^ 2 * (k' + m + 4) ^ 2 ≤
      (Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos Q) (Nat.succ_pos w))
  have hpw' : idx * (2 * (k' + 3) + 12) ≤ 6 * (k' + m + 4) ^ 2 := by
    have h1 : idx ≤ k' + m + 4 := by omega
    have h2 : 2 * (k' + 3) + 12 ≤ 6 * (k' + m + 4) := by omega
    calc idx * (2 * (k' + 3) + 12) ≤ (k' + m + 4) * (6 * (k' + m + 4)) := Nat.mul_le_mul h1 h2
      _ = 6 * (k' + m + 4) ^ 2 := by ring
  have hw_le : w ≤ (Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) :=
    le_trans (by omega : w ≤ w + 1)
      (le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q))
        (Nat.le_mul_of_pos_right _ (le_trans (by omega : 1 ≤ (k' + m + 4) ^ 2) hP_ge_S)))
  omega
private theorem nat_final_arith (Q w k' m clen B : ℕ) (hB : B = 6400 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m +
  4) ^ 2)) + 6400)
    (hcl : clen ≤ 160 * (Q + m + 2)) :
    clen * (B + 1) + 1 ≤
      3000000 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) * (Q + m + 2) + 3000000 := by
  let M0 := (Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)
  have hM0 : 1 ≤ M0 := by
    have hP : 1 ≤ (k' + 2) ^ 2 * (k' + m + 4) ^ 2 := by
      rw [Nat.pow_two, Nat.pow_two]
      exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.mul_pos (by omega) (by omega))
    exact Nat.mul_pos (Nat.mul_pos (Nat.succ_pos Q) (Nat.succ_pos w)) hP
  have hB1 : B + 1 ≤ 12801 * M0 := by rw [hB]; dsimp only [M0]; omega
  calc clen * (B + 1) + 1
      ≤ 160 * (Q + m + 2) * (12801 * M0) + 1 := Nat.add_le_add_right (Nat.mul_le_mul hcl hB1) 1
    _ = 2048160 * (M0 * (Q + m + 2)) + 1 := by ring
    _ ≤ 3000000 * (M0 * (Q + m + 2)) + 3000000 := by omega
    _ = 3000000 * M0 * (Q + m + 2) + 3000000 := by ring
/-- Polynomial AST size and linear negation-depth bounds for `nonAcceptingCompRegexWith M x k'`. -/
theorem nonAcceptingCompRegexWith_metrics (M : SM73TM) (x : List Bool) (k' : ℕ) :
    (nonAcceptingCompRegexWith M x k').size ≤ compRegexPolyBound M.numStates (max 1 x.length) k' ∧
    (nonAcceptingCompRegexWith M x k').negDepth ≤ 4 * (k' + 1) + 10 := by
  let m := max 1 x.length; let Q := M.numStates; let w := wCell M
  let B := 6400 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) + 6400
  have hw_eq : w + 1 = Nat.log 2 (Q + 1) + 5 := by simp [w, wCell, stateWidth, Q]
  have hsig := SFRegex.sigmaStar_metrics (α := SM73Alpha (k' + 3))
  have hno0 := noMarkGe_size_le (k' + 3) (k' + 1); have hno1 := noMarkGe_size_le (k' + 3) (k' + 2)
  have hn0d := noMarkGe_negDepth_le (k' + 3) (k' + 1); have hn1d := noMarkGe_negDepth_le (k' + 3) (k' + 2)
  have hbw := bitsLen_size_le (k' + 3) w; have hbc := badCellRegex_metrics M (k' + 3)
  have hpow : ∀ n, ((blkK (k' + 3) (k' + 1) (by omega)).pow n).size ≤ n * (2 * (k' + 3) + 12) + 1 ∧
      ((blkK (k' + 3) (k' + 1) (by omega)).pow n).negDepth ≤ 2 := fun n =>
    ⟨le_trans (SFRegex.pow_size_le _ n)
      (Nat.add_le_add_right (Nat.mul_le_mul_left n (by simp only [blkK, SFRegex.size]; omega)) 1),
     le_trans (SFRegex.pow_negDepth _ n) (by simp only [blkK, SFRegex.negDepth]; omega)⟩
  have hcm : ∀ c, (cellRegex M (k' + 3) c).size ≤ 6 * w + 20 ∧ (cellRegex M (k' + 3) c).negDepth ≤ 3 := fun c =>
    ⟨le_trans (cell_metrics M (k' + 3) c).1 (by omega), by simp [(cell_metrics M (k' + 3) c).2.1]⟩
  have hncm : ∀ c, (notCellRegex M (k' + 3) c).size ≤ 6 * w + 20 ∧ (notCellRegex M (k' + 3) c).negDepth ≤ 3 := fun c
    =>
    ⟨le_trans (cell_metrics M (k' + 3) c).2.2.1 (by omega), (cell_metrics M (k' + 3) c).2.2.2.1⟩
  have hnhm : (noHeadRegex M (k' + 3)).size ≤ 6 * w + 20 ∧ (noHeadRegex M (k' + 3)).negDepth ≤ 3 :=
    ⟨le_trans (cell_metrics M (k' + 3) (none, .blank)).2.2.2.2.1 (by omega),
     by simp [(cell_metrics M (k' + 3) (none, .blank)).2.2.2.2.2]⟩
  have hblm : (bitsLen (k' + 3) w).size ≤ 6 * w + 20 ∧ (bitsLen (k' + 3) w).negDepth ≤ 3 :=
    ⟨by omega, by simp [bitsLen_negDepth]⟩
  have hsmall : ∀ {s d : ℕ}, s ≤ 12 * (k' + 3) + 18 * w + 160 → d ≤ 3 → s ≤ B ∧ d ≤ 4 * (k' + 1) + 10 := by
    intro s d hs hd; refine ⟨?_, by omega⟩
    have h2 : 12 * (k' + 3) + 18 * w + 160 ≤
        6400 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) + 6400 := by
      have hA : k' + 3 + w ≤ (Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) := by
        have hS : k' + 3 ≤ (k' + m + 4) ^ 2 := by
          rw [Nat.pow_two]; exact le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
        have hP : (k' + m + 4) ^ 2 ≤ (k' + 2) ^ 2 * (k' + m + 4) ^ 2 := by
          rw [Nat.pow_two (k' + 2)]; exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
        have hw1 : w ≤ w * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) := Nat.le_mul_of_pos_right w (by omega)
        have hC : (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) =
            w * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) + (k' + 2) ^ 2 * (k' + m + 4) ^ 2 := by ring
        have hD : (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) ≤
            (Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2) :=
          Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos Q))
        omega
      omega
    exact le_trans hs h2
  have hclause : ∀ e ∈ compDefectClauses M x k', e.size ≤ B ∧ e.negDepth ≤ 4 * (k' + 1) + 10 := by
    intro e he; dsimp only [compDefectClauses] at he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((rfl | rfl | rfl | rfl) | hinit) | hstep
    · exact ⟨by simp only [SFRegex.size, hsig.1, B]; omega, by simp only [SFRegex.negDepth, hsig.2]; omega⟩
    · exact ⟨by simp only [SFRegex.size, B]; omega, by simp [SFRegex.negDepth]⟩
    · have hbf1 := badFrameRegex_size_le (k' + 3) (max 1 x.length) (k' + 1) (by omega) (wCell M) (badCellRegex M (k' +
      3))
      have hbf2 := badFrameRegex_negDepth_le (k' + 3) (max 1 x.length) (k' + 1) (by omega) (wCell M) (badCellRegex M
        (k' + 3))
      have hA := nat_badRow_arith Q w k' m
        (badFrameRegex (k' + 3) (max 1 x.length) (k' + 1) (by omega) (wCell M) (badCellRegex M (k' + 3))).size
        (noMarkGe (k' + 3) (k' + 2)).size (badCellRegex M (k' + 3)).size hbf1 hno1 hbc.1
      exact ⟨by simp only [SFRegex.size, SFRegex.sfInter_size, hsig.1, B]; omega,
        by simp only [SFRegex.negDepth, SFRegex.sfInter_negDepth, hsig.2]; omega⟩
    · dsimp only [compLastRowClause]
      have ha1 := SFRegex.unionList_size_le
        (es := SM73TapeSym.all.map fun g => cellRegex M (k' + 3) (some M.qAccept, g)) (B := 2 * w + 2)
        (fun f hf => by rcases List.mem_map.mp hf with ⟨g, _, rfl⟩; exact (cell_metrics M (k' + 3) _).1)
      have ha2 : (SFRegex.unionList (SM73TapeSym.all.map fun g => cellRegex M (k' + 3) (some M.qAccept, g))).negDepth
        ≤ 0 :=
        SFRegex.unionList_negDepth_le fun f hf => by
          rcases List.mem_map.mp hf with ⟨g, _, rfl⟩; simp [(cell_metrics M (k' + 3) _).2.1]
      have hlen8 : (SM73TapeSym.all.map fun g => cellRegex M (k' + 3) (some M.qAccept, g)).length = 8 := rfl
      rw [hlen8] at ha1
      have hs' : (SFRegex.sigmaStar.concat ((SFRegex.char (SM73Alpha.mark ⟨k' + 2, by omega⟩)).concat
          (((noMarkGe (k' + 3) (k' + 2)).sfInter (SFRegex.sigmaStar.concat
            ((SFRegex.unionList (SM73TapeSym.all.map fun g => cellRegex M (k' + 3) (some M.qAccept, g))).concat
              ((SFRegex.char (SM73Alpha.mark ⟨k' + 1, by omega⟩)).concat .sigmaStar))).compl).concat
            (.char (.mark ⟨k' + 2, by omega⟩))))).size ≤ 12 * (k' + 3) + 18 * w + 160 := by
        simp only [SFRegex.size, SFRegex.sfInter_size, hsig.1]; omega
      exact ⟨(hsmall hs' (le_refl 3)).1, by simp only [SFRegex.negDepth, SFRegex.sfInter_negDepth, hsig.2]; omega⟩
    · dsimp only [compInitClauses] at hinit
      rcases List.mem_cons.mp hinit with rfl | hpc
      · have hp := hpow (max 1 x.length); have hc := cell_metrics M (k' + 3) (none, .blank)
        have hA := nat_init_arith Q w k' m m ((blkK (k' + 3) (k' + 1) (by omega)).pow (max 1 x.length)).size
          (notCellRegex M (k' + 3) (none, .blank)).size (noMarkGe (k' + 3) (k' + 2)).size
          (le_refl m) hp.1 hc.2.2.1 hno1
        exact ⟨by simp only [SFRegex.size, hsig.1, B]; omega, by simp only [SFRegex.negDepth, hsig.2]; omega⟩
      · rcases List.mem_map.mp hpc with ⟨i, _, rfl⟩
        have hp := hpow i.val; have hc := cell_metrics M (k' + 3) (initCellAt M x i.val)
        have hA := nat_init_arith Q w k' m i.val ((blkK (k' + 3) (k' + 1) (by omega)).pow i.val).size
          (notCellRegex M (k' + 3) (initCellAt M x i.val)).size (noMarkGe (k' + 3) (k' + 1)).size
          (le_of_lt i.isLt) hp.1 hc.2.2.1 hno0
        exact ⟨by simp only [SFRegex.size, hsig.1, B]; omega, by simp only [SFRegex.negDepth, hsig.2]; omega⟩
    · dsimp only [compStepSuccClauses] at hstep
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hstep
      rcases hstep with ((((hL0 | hL1) | hL2) | ((hR0 | hR1) | hR2)) | (rfl | rfl | rfl)) | hI2
      · rcases List.mem_map.mp hL0 with ⟨g, _, rfl⟩
        have h := compLeftWrap_metrics k' w (hcm (none, g)) hnhm (hncm (none, g)); exact hsmall h.1 h.2
      · rcases List.mem_flatMap.mp hL1 with ⟨q, _, hq⟩; rcases List.mem_map.mp hq with ⟨g, _, rfl⟩
        have h := compLeftWrap_metrics k' w (hcm (some q, g)) hblm (hncm (midHeadNext M true false q g))
        exact hsmall h.1 h.2
      · rcases List.mem_flatMap.mp hL2 with ⟨qR, _, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨gR, _, h2⟩
        rcases List.mem_map.mp h2 with ⟨g, _, rfl⟩
        have h := compLeftWrap_metrics k' w (hcm (none, g)) (hcm (some qR, gR)) (hncm (fromRightNext M qR gR g))
        exact hsmall h.1 h.2
      · rcases List.mem_map.mp hR0 with ⟨g, _, rfl⟩
        have h := compRightWrap_metrics k' w hnhm (hcm (none, g)) (hncm (none, g)); exact hsmall h.1 h.2
      · rcases List.mem_flatMap.mp hR1 with ⟨q, _, hq⟩; rcases List.mem_map.mp hq with ⟨g, _, rfl⟩
        have h := compRightWrap_metrics k' w hblm (hcm (some q, g)) (hncm (midHeadNext M false true q g))
        exact hsmall h.1 h.2
      · rcases List.mem_flatMap.mp hR2 with ⟨qL, _, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨gL, _, h2⟩
        rcases List.mem_map.mp h2 with ⟨g, _, rfl⟩
        have h := compRightWrap_metrics k' w (hcm (some qL, gL)) (hcm (none, g)) (hncm (fromLeftNext M qL gL g))
        exact hsmall h.1 h.2
      · exact compIntWrap_metrics M m k' hnhm (by simp [SM73TapeSym.all]; omega) fun s hs => by
          rcases List.mem_map.mp hs with ⟨g, _, rfl⟩; exact compSide_metrics k' w (hcm _) hnhm (hncm _)
      · exact compIntWrap_metrics M m k' hblm (by
          simp only [List.length_flatMap, List.length_map, SM73TapeSym.all, List.length_cons, List.length_nil]
          have := sum_map_const_finRange Q 8
          simpa [this] using (by omega : Q * 8 ≤ 64 * (Q + 1))) fun s hs => by
          rcases List.mem_flatMap.mp hs with ⟨q, _, hq⟩; rcases List.mem_map.mp hq with ⟨g, _, rfl⟩
          exact compSide_metrics k' w (hcm _) hblm (hncm _)
      · exact compIntWrap_metrics M m k' hblm (by
          simp only [List.length_flatMap, SM73TapeSym.all,
            List.length_cons, List.length_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
          have := sum_map_const_finRange Q 64
          simpa [this] using (by omega : Q * 64 ≤ 64 * (Q + 1))) fun s hs => by
          rcases List.mem_flatMap.mp hs with ⟨qR, _, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨gR, _, h2⟩
          rcases List.mem_map.mp h2 with ⟨g, _, rfl⟩; exact compSide_metrics k' w (hcm _) (hcm _) (hncm _)
      · rcases List.mem_flatMap.mp hI2 with ⟨qL, _, h1⟩; rcases List.mem_map.mp h1 with ⟨gL, _, rfl⟩
        exact compIntWrap_metrics M m k' (hcm _) (by simp [SM73TapeSym.all]; omega) fun s hs => by
          rcases List.mem_map.mp hs with ⟨g, _, rfl⟩; exact compSide_metrics k' w (hcm _) hblm (hncm _)
  have hcl_len : (compDefectClauses M x k').length ≤ 160 * (Q + m + 2) := by
    dsimp only [compDefectClauses, compInitClauses, compStepSuccClauses]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map, List.length_finRange,
      List.length_flatMap, SM73TapeSym.all, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    have h8 := sum_map_const_finRange M.numStates 8
    have h64 : ((List.finRange M.numStates).map
        (fun _ => 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 +
          (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 0))))))))).sum =
        M.numStates * 64 := sum_map_const_finRange M.numStates 64
    simp only [h8, h64]; dsimp only [Q, m]; omega
  refine ⟨?_, SFRegex.unionList_negDepth_le (fun e he => (hclause e he).2)⟩
  have hu := SFRegex.unionList_size_le (fun e he => (hclause e he).1)
  have hfin := nat_final_arith Q w k' m (compDefectClauses M x k').length B rfl hcl_len
  have hbound : (nonAcceptingCompRegexWith M x k').size ≤
      3000000 * ((Q + 1) * (w + 1) * ((k' + 2) ^ 2 * (k' + m + 4) ^ 2)) * (Q + m + 2) + 3000000 :=
    le_trans hu hfin
  rw [hw_eq] at hbound; exact hbound
/-- Polynomial AST size and linear negation-depth bounds for `nonAcceptingCompRegexFive M x k'`. -/
theorem nonAcceptingCompRegexFive_metrics (M : SM73TM) (x : List Bool) (k' : ℕ) :
    (nonAcceptingCompRegexFive M x k').size ≤
      (4 * (k' + 3) + 215) * compRegexPolyBound M.numStates (max 1 x.length) k' + (4 * (k' + 3) + 201) ∧
    (nonAcceptingCompRegexFive M x k').negDepth ≤ 12 * (k' + 1) + 35 := by
  have hm := nonAcceptingCompRegexWith_metrics M x k'
  exact ⟨le_trans (compileToFive_size_le (k' + 3) _) (by nlinarith only [hm.1]),
    le_trans (compileToFive_negDepth_le (k' + 3) _) (by omega)⟩

/-!
### Section 1B: Exact Universality Equivalence for `nonAcceptingCompRegexFive`
-/
private theorem pairBits_valid (K : ℕ) (p : Bool × Bool) :
    (pairBits (K := K) p).length = 2 ∧ ∀ c ∈ pairBits (K := K) p, c = .b0 ∨ c = .b1 := by
  rcases p with ⟨a, b⟩; cases a <;> cases b <;> simp [pairBits, boolSym]
private theorem mark_lt_mem_noMarkGe {K a b : ℕ} (ha : a < K) (hab : a < b) :
    [SM73Alpha.mark ⟨a, ha⟩] ∈ (noMarkGe K b).lang :=
  (noMarkGe_lang K b _).mpr fun s hs h => by
    simp only [List.mem_singleton] at h; have := congrArg Fin.val (SM73Alpha.mark.inj h); dsimp at this; omega
private theorem range_map_getElem?_eq {α : Type*} (f : ℕ → α) {N j : ℕ} (hj : j < N) {x : α}
    (h : ((List.range N).map f)[j]? = some x) : x = f j := by
  rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem_map, List.getElem_range] at h
  exact (Option.some.inj h).symm
private theorem delim_flatMap_prefix_eq {α : Type*} (sep : α) {xs₁ xs₂ : List (List α)} {r₁ r₂ : List α}
    (h1 : ∀ x ∈ xs₁, sep ∉ x) (h2 : ∀ x ∈ xs₂, sep ∉ x) (hlen : xs₁.length = xs₂.length)
    (heq : xs₁.flatMap (· ++ [sep]) ++ r₁ = xs₂.flatMap (· ++ [sep]) ++ r₂) :
    xs₁ = xs₂ ∧ r₁ = r₂ := by
  induction xs₁ generalizing xs₂ with
  | nil =>
    cases xs₂ with
    | nil => exact ⟨rfl, by simpa using heq⟩
    | cons _ _ => simp at hlen
  | cons a xs₁ ih =>
    cases xs₂ with
    | nil => simp at hlen
    | cons b xs₂ =>
      simp only [List.flatMap_cons, List.append_assoc] at heq
      obtain ⟨hab, hrest⟩ := delim_prefix_unique sep (h1 a List.mem_cons_self) (h2 b List.mem_cons_self)
        (by simpa [List.append_assoc] using heq)
      subst hab
      obtain ⟨hxs, hr⟩ := ih (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
        (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) (Nat.succ.inj hlen) hrest
      exact ⟨congrArg (a :: ·) hxs, hr⟩
private theorem configCell_eq_some {M : SM73TM} {S : ℕ} {C : TMConfig M S} {i : Fin S}
    {q : Fin M.numStates} {g : SM73TapeSym} (h : configCell C i = (some q, g)) :
    C.head = i ∧ C.state = q ∧ C.tape i = g := by
  by_cases hc : C.head = i
  · simp only [configCell, hc, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at h; exact ⟨hc, h.1, h.2⟩
  · simp only [configCell, hc, ↓reduceIte, Prod.mk.injEq, reduceCtorEq, false_and] at h
private theorem configCell_eq_none {M : SM73TM} {S : ℕ} {C : TMConfig M S} {i : Fin S}
    {g : SM73TapeSym} (h : configCell C i = (none, g)) : C.head ≠ i ∧ C.tape i = g := by
  by_cases hc : C.head = i
  · simp only [configCell, hc, ↓reduceIte, Prod.mk.injEq, reduceCtorEq, false_and] at h
  · simp only [configCell, hc, ↓reduceIte, Prod.mk.injEq, true_and] at h; exact ⟨hc, h⟩
private theorem noHead_configCell {M : SM73TM} {S : ℕ} {C : TMConfig M S} {i : Fin S}
    (h : (configCell C i).1 = none) : C.head ≠ i := by
  by_cases hc : C.head = i
  · simp only [configCell, hc, ↓reduceIte, reduceCtorEq] at h
  · exact hc
private theorem comp_grid_row0_eq (M : SM73TM) (x : List Bool) (k' : ℕ)
    (rows : List (List (SM73Alpha (k' + 3)))) (hpos_rows : 0 < rows.length)
    (grid : Fin rows.length → Fin (tower (k' + 1) (max 1 x.length)) → TapeCell M)
    (hgrid : ∀ t : Fin rows.length, rows[t.val] = frame (k' + 3) (max 1 x.length) (k' + 1) (by omega)
      (fun i => cellToBits M (k' + 3) (grid t i)))
    (w0 : List (SM73Alpha (k' + 3)))
    (hw_rows : w0 = [.mark ⟨k' + 2, by omega⟩] ++ rows.flatMap (· ++ [.mark ⟨k' + 2, by omega⟩]))
    (hinitC : ∀ e ∈ compInitClauses M x k', w0 ∉ e.lang) :
    ∀ i : Fin (tower (k' + 1) (max 1 x.length)),
      grid ⟨0, hpos_rows⟩ i = configCell (M.initConfig x (tower (k' + 1) (max 1 x.length))
        (tower_pos (Nat.le_max_left 1 x.length))) i := by
  let K := k' + 3; let m := max 1 x.length; let S := tower (k' + 1) m
  have hm : 1 ≤ m := Nat.le_max_left 1 x.length; have hS : 0 < S := tower_pos hm
  have hk' : k' < K := (by omega); have hk : k' + 1 < K := (by omega); have hk1 : k' + 2 < K := (by omega)
  let addrF (q : Fin S) : List (SM73Alpha K) :=
    frame K m k' hk' (fun p => pairBits (addrBits (tower k' m) q.val p.val))
  have haddr_no : ∀ q, addrF q ∈ (noMarkGe K (k' + 1)).lang := fun q =>
    frame_mem_noMarkGe_succ hk' (fun p c hc => (pairBits_valid K _).2 c hc)
  let u0 : Fin rows.length := ⟨0, hpos_rows⟩
  let bs0 : List (List (SM73Alpha K)) := (List.finRange S).map (fun q => addrF q ++ cellToBits M K (grid u0 q))
  have hbs0_no : ∀ b ∈ bs0, b ∈ (noMarkGe K (k' + 1)).lang := fun b hb => by
    rcases List.mem_map.mp hb with ⟨q, _, rfl⟩
    exact noMarkGe_append (haddr_no q) (bits_mem_noMarkGe (cellToBits_bits M K _))
  have hbs0_fr : rows[0] = [.mark ⟨k' + 1, hk⟩] ++ bs0.flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) := by
    rw [hgrid u0]; simp only [frame, bs0, addrF, List.flatMap_map]; rfl
  have hw0 : w0 = [.mark ⟨k' + 2, hk1⟩] ++ rows[0] ++ [.mark ⟨k' + 2, hk1⟩] ++
      (rows.drop 1).flatMap (· ++ [.mark ⟨k' + 2, hk1⟩]) := by
    have hd : rows = rows[0] :: rows.drop 1 := (List.getElem_cons_drop hpos_rows).symm
    rw [hw_rows]; conv_lhs => rw [hd]
    simp only [List.flatMap_cons, List.append_assoc]
  have hm_le_S : m ≤ S := tower_mono_left (Nat.zero_le (k' + 1)) m
  intro i; have hiLt : i.val < S := i.isLt; rw [configCell_initConfig]
  by_cases him : i.val < m
  · by_contra hne; apply hinitC _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨⟨i.val, him⟩, List.mem_finRange _, rfl⟩))
    simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff, SFRegex.sigmaStar_lang, Set.mem_univ]
    have hsp : bs0 = bs0.take i.val ++ [addrF i ++ cellToBits M K (grid u0 i)] ++ bs0.drop (i.val + 1) := by
      have h1 := List.take_append_drop i.val bs0
      have hd : bs0.drop i.val = (addrF i ++ cellToBits M K (grid u0 i)) :: bs0.drop (i.val + 1) := by
        rw [← List.getElem_cons_drop (by simp [bs0]; exact hiLt)]; simp [bs0]
      rw [hd] at h1; simpa [List.append_assoc] using h1.symm
    have hpow_m : (bs0.take i.val).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ∈ ((blkK K (k' + 1) hk).pow i.val).lang :=
      (blkKPow_lang hk i.val _).mpr ⟨_, List.length_take_of_le (by simp [bs0]; omega),
        fun b hb => hbs0_no b (List.mem_of_mem_take hb), rfl⟩
    have hnotc : cellToBits M K (grid u0 i) ∈ (notCellRegex M K (initCellAt M x i.val)).lang :=
      (notCellRegex_lang M K _ _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _,
        fun h => hne (cellToBits_injective h)⟩
    let tailI := (bs0.drop (i.val + 1)).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ++
      [.mark ⟨k' + 2, hk1⟩] ++ (rows.drop 1).flatMap (· ++ [.mark ⟨k' + 2, hk1⟩])
    refine ⟨[.mark ⟨k' + 2, hk1⟩], _, rfl, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl,
      ⟨(bs0.take i.val).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]), _, hpow_m, ⟨addrF i, _, haddr_no i,
        ⟨cellToBits M K (grid u0 i), _, hnotc, ⟨[.mark ⟨k' + 1, hk⟩], tailI, rfl, trivial, rfl⟩, rfl⟩, rfl⟩,
      rfl⟩, rfl⟩, ?_⟩
    rw [hw0, hbs0_fr]
    conv_rhs => rw [hsp, List.flatMap_append, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    simp [tailI, List.append_assoc]
  · have hinit_blank : initCellAt M x i.val = (none, .blank) := by
      have hge : x.length ≤ i.val := by have : x.length ≤ m := Nat.le_max_right 1 x.length; omega
      simp [initCellAt, show i.val ≠ 0 by omega, List.getElem?_eq_none hge]
    rw [hinit_blank]; by_contra hne; apply hinitC _ List.mem_cons_self
    simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff, SFRegex.sigmaStar_lang, Set.mem_univ]
    have hmid_sp : bs0.drop m = (bs0.drop m).take (i.val - m) ++
        [addrF i ++ cellToBits M K (grid u0 i)] ++ (bs0.drop m).drop (i.val - m + 1) := by
      have h1 := List.take_append_drop (i.val - m) (bs0.drop m)
      have hlt : i.val - m < (bs0.drop m).length := by simp [bs0]; omega
      have hd : (bs0.drop m).drop (i.val - m) =
          (addrF i ++ cellToBits M K (grid u0 i)) :: (bs0.drop m).drop (i.val - m + 1) := by
        rw [← List.getElem_cons_drop hlt]; simp [bs0, show m + (i.val - m) = i.val by omega]
      rw [hd] at h1; simpa [List.append_assoc] using h1.symm
    have hpow_m : (bs0.take m).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ∈ ((blkK K (k' + 1) hk).pow m).lang :=
      (blkKPow_lang hk m _).mpr ⟨_, List.length_take_of_le (by simp [bs0, hm_le_S]),
        fun b hb => hbs0_no b (List.mem_of_mem_take hb), rfl⟩
    have hnm1 : ((bs0.drop m).take (i.val - m)).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ++ addrF i ∈
        (noMarkGe K (k' + 2)).lang :=
      noMarkGe_append (flatMap_mem_noMarkGe_succ hk
        fun b hb => hbs0_no b (List.mem_of_mem_drop (List.mem_of_mem_take hb)))
        (noMarkGe_mono (Nat.le_succ _) (haddr_no i))
    have hnm2 : ((bs0.drop m).drop (i.val - m + 1)).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ∈
        (noMarkGe K (k' + 2)).lang :=
      flatMap_mem_noMarkGe_succ hk fun b hb => hbs0_no b (List.mem_of_mem_drop (List.mem_of_mem_drop hb))
    have hnotc : cellToBits M K (grid u0 i) ∈ (notCellRegex M K (none, .blank)).lang :=
      (notCellRegex_lang M K _ _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _,
        fun h => hne (cellToBits_injective h)⟩
    let tailM := (rows.drop 1).flatMap (· ++ [.mark ⟨k' + 2, hk1⟩])
    refine ⟨[.mark ⟨k' + 2, hk1⟩], _, rfl, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl,
      ⟨(bs0.take m).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]), _, hpow_m,
        ⟨((bs0.drop m).take (i.val - m)).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ++ addrF i, _, hnm1,
          ⟨cellToBits M K (grid u0 i), _, hnotc, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl,
            ⟨((bs0.drop m).drop (i.val - m + 1)).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]), _, hnm2,
              ⟨[.mark ⟨k' + 2, hk1⟩], tailM, rfl, trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
    rw [hw0, hbs0_fr]
    conv_rhs => rw [← List.take_append_drop m bs0, hmid_sp, List.flatMap_append, List.flatMap_append,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    simp [tailM, List.append_assoc]
private theorem comp_grid_step_row (M : SM73TM) (x : List Bool) (k' : ℕ) (rows : List (List (SM73Alpha (k' + 3))))
    (grid : Fin rows.length → Fin (tower (k' + 1) (max 1 x.length)) → TapeCell M)
    (hgrid : ∀ t : Fin rows.length, rows[t.val] = frame (k' + 3) (max 1 x.length) (k' + 1) (by omega)
      (fun i => cellToBits M (k' + 3) (grid t i)))
    (w0 : List (SM73Alpha (k' + 3)))
    (hw_rows : w0 = [.mark ⟨k' + 2, by omega⟩] ++ rows.flatMap (· ++ [.mark ⟨k' + 2, by omega⟩]))
    (hstepC : ∀ e ∈ compStepSuccClauses M (max 1 x.length) k', w0 ∉ e.lang)
    (t : ℕ) (ht : t + 1 < rows.length)
    (hprev : ∀ i, grid ⟨t, Nat.lt_of_succ_lt ht⟩ i =
      configCell (M.runConfig x (tower (k' + 1) (max 1 x.length)) (tower_pos (Nat.le_max_left 1 x.length)) t) i) :
    ∀ i, grid ⟨t + 1, ht⟩ i =
      configCell (M.stepConfig
        (M.runConfig x (tower (k' + 1) (max 1 x.length)) (tower_pos (Nat.le_max_left 1 x.length)) t)) i := by
  let K := k' + 3; let m := max 1 x.length; let S := tower (k' + 1) m
  have hm : 1 ≤ m := Nat.le_max_left 1 x.length; have hS : 0 < S := tower_pos hm
  have hS2 : 2 ≤ S := by
    have h1 : 1 ≤ tower k' m := tower_pos hm; simpa [S, tower_succ] using Nat.pow_le_pow_right (by decide : 0 < 2) h1
  have hk' : k' < K := (by omega); have hk : k' + 1 < K := (by omega); have hk1 : k' + 2 < K := (by omega)
  let addrF (q : Fin S) : List (SM73Alpha K) :=
    frame K m k' hk' (fun p => pairBits (addrBits (tower k' m) q.val p.val))
  have haddr_no : ∀ q, addrF q ∈ (noMarkGe K (k' + 1)).lang := fun q =>
    frame_mem_noMarkGe_succ hk' (fun p c hc => (pairBits_valid K _).2 c hc)
  let mkBs (u : Fin rows.length) : List (List (SM73Alpha K)) :=
    (List.finRange S).map (fun q => addrF q ++ cellToBits M K (grid u q))
  have hmkBs_no : ∀ u b, b ∈ mkBs u → b ∈ (noMarkGe K (k' + 1)).lang := fun u b hb => by
    rcases List.mem_map.mp hb with ⟨q, _, rfl⟩
    exact noMarkGe_append (haddr_no q) (bits_mem_noMarkGe (cellToBits_bits M K _))
  have hmkBs_fr : ∀ u, rows[u.val] = [.mark ⟨k' + 1, hk⟩] ++ (mkBs u).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) :=
    fun u => by rw [hgrid u]; simp only [frame, mkBs, addrF, List.flatMap_map]; rfl
  intro i; have hiLt : i.val < S := i.isLt; let C := M.runConfig x S hS t
  obtain ⟨preW, postW, hsplitW⟩ := delim_adj_block_mem_split (SM73Alpha.mark ⟨k' + 2, hk1⟩) ht
  have hcases := configCell_stepConfig_cases M C i
  let u0 : Fin rows.length := ⟨t, Nat.lt_of_succ_lt ht⟩; let u1 : Fin rows.length := ⟨t + 1, ht⟩
  have hprev' : ∀ j : Fin S, grid u0 j = configCell C j := hprev
  by_cases hi0 : i.val = 0
  · have hi_eq : i = ⟨0, hS⟩ := Fin.ext hi0; let i1 : Fin S := ⟨1, by omega⟩
    have hfireL : ∀ (r0 r1 : SFRegex (SM73Alpha K)) (c : TapeCell M),
        compLeftWrap k' r0 r1 (notCellRegex M K c) ∈ compStepSuccClauses M m k' →
        cellToBits M K (grid u0 i) ∈ r0.lang → cellToBits M K (grid u0 i1) ∈ r1.lang → grid u1 i = c := by
      intro r0 r1 c hmem hr0 hr1; by_contra hne; apply hstepC _ hmem
      simp only [compLeftWrap, SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
        Set.mem_singleton_iff]
      have hnotc : cellToBits M K (grid u1 i) ∈ (notCellRegex M K c).lang :=
        (notCellRegex_lang M K c _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _,
          fun h => hne (cellToBits_injective h)⟩
      have hsp0 : mkBs u0 = [addrF i ++ cellToBits M K (grid u0 i),
          addrF i1 ++ cellToBits M K (grid u0 i1)] ++ (mkBs u0).drop 2 := by
        have h1 := List.take_append_drop 2 (mkBs u0)
        have ht2 : (mkBs u0).take 2 =
            [(mkBs u0)[0]'(by simp [mkBs]; omega), (mkBs u0)[1]'(by simp [mkBs]; omega)] := by
          rw [List.take_succ_eq_append_getElem (by simp [mkBs]; omega),
            List.take_succ_eq_append_getElem (by simp [mkBs]; omega)]; simp
        have he0 : (mkBs u0)[0]'(by simp [mkBs]; omega) = addrF i ++ cellToBits M K (grid u0 i) := by
          rw [hi_eq]; simp only [mkBs, List.getElem_map, List.getElem_finRange]; rfl
        have he1 : (mkBs u0)[1]'(by simp [mkBs]; omega) = addrF i1 ++ cellToBits M K (grid u0 i1) := by
          simp only [mkBs, i1, List.getElem_map, List.getElem_finRange]; rfl
        rw [he0, he1] at ht2; rw [ht2] at h1; exact h1.symm
      have hsp1 : mkBs u1 = [addrF i ++ cellToBits M K (grid u1 i)] ++ (mkBs u1).drop 1 := by
        have h1 := List.take_append_drop 1 (mkBs u1)
        have ht1 : (mkBs u1).take 1 = [(mkBs u1)[0]'(by simp [mkBs]; omega)] := by
          rw [List.take_succ_eq_append_getElem (by simp [mkBs]; omega)]; simp
        have he0 : (mkBs u1)[0]'(by simp [mkBs]; omega) = addrF i ++ cellToBits M K (grid u1 i) := by
          rw [hi_eq]; simp only [mkBs, List.getElem_map, List.getElem_finRange]; rfl
        rw [he0] at ht1; rw [ht1] at h1; exact h1.symm
      refine ⟨preW, _, trivial, ⟨[.mark ⟨k' + 2, hk1⟩], _, rfl, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl,
        ⟨addrF i, _, haddr_no i, ⟨_, _, hr0, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl,
          ⟨addrF i1, _, haddr_no i1, ⟨_, _, hr1, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl,
            ⟨((mkBs u0).drop 2).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]), _,
              flatMap_mem_noMarkGe_succ hk (fun b hb => hmkBs_no u0 b (List.mem_of_mem_drop hb)),
              ⟨[.mark ⟨k' + 2, hk1⟩], _, rfl, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl,
                ⟨addrF i, _, haddr_no i, ⟨_, _, hnotc, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl,
                  ⟨((mkBs u1).drop 1).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]), _,
                    flatMap_mem_noMarkGe_succ hk (fun b hb => hmkBs_no u1 b (List.mem_of_mem_drop hb)),
                    ⟨[.mark ⟨k' + 2, hk1⟩], postW, rfl, trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
            rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
      rw [hw_rows, hsplitW, hmkBs_fr u0, hmkBs_fr u1]
      conv_rhs => rw [hsp0, hsp1]
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]; simp [List.append_assoc]
    by_cases hhi : C.head = i
    · have h1 : decide (i.val = 0) = true := decide_eq_true hi0
      have h2 : decide (i.val + 1 = S) = false := decide_eq_false (by omega); rw [hcases.1 hhi, h1, h2]
      exact hfireL _ _ _ (by
          simp only [compStepSuccClauses, List.mem_append]; left; left; left; left; right
          exact List.mem_flatMap.mpr ⟨C.state, List.mem_finRange _,
            List.mem_map.mpr ⟨C.tape i, (C.tape i).mem_all, rfl⟩⟩)
        (by rw [hprev' i]; simp [K, configCell, hhi, cellRegex, SFRegex.exactWord_lang])
        ((bitsLen_lang K (wCell M) _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _⟩)
    · by_cases hR : C.head = i1
      · rw [hcases.2.2.1 (by omega) (by simpa [hi0] using hR)]
        exact hfireL _ _ _ (by
            simp only [compStepSuccClauses, List.mem_append]; left; left; left; right
            exact List.mem_flatMap.mpr ⟨C.state, List.mem_finRange _, List.mem_flatMap.mpr
              ⟨C.tape C.head, (C.tape C.head).mem_all, List.mem_map.mpr ⟨C.tape i, (C.tape i).mem_all, rfl⟩⟩⟩)
          (by rw [hprev' i]; simp [K, configCell, hhi, cellRegex, SFRegex.exactWord_lang])
          (by rw [hprev' i1]; simp [K, configCell, hR, cellRegex, SFRegex.exactWord_lang])
      · rw [hcases.2.2.2 hhi (by omega) (fun _ he => hR (Fin.ext (by dsimp [i1]; omega)))]
        exact hfireL _ _ _ (by
            simp only [compStepSuccClauses, List.mem_append]; left; left; left; left; left
            exact List.mem_map.mpr ⟨C.tape i, (C.tape i).mem_all, rfl⟩)
          (by rw [hprev' i]; simp [K, configCell, hhi, cellRegex, SFRegex.exactWord_lang])
          ((noHeadRegex_cell_iff M K _).mpr (by rw [hprev' i1]; simp [configCell, hR]))
  · by_cases hiS : i.val + 1 = S
    · let iL : Fin S := ⟨S - 2, by omega⟩; have hi_eq : i = ⟨S - 1, by omega⟩ := Fin.ext (by dsimp; omega)
      have hfireR : ∀ (rL rM : SFRegex (SM73Alpha K)) (c : TapeCell M),
          compRightWrap k' rL rM (notCellRegex M K c) ∈ compStepSuccClauses M m k' →
          cellToBits M K (grid u0 iL) ∈ rL.lang → cellToBits M K (grid u0 i) ∈ rM.lang → grid u1 i = c := by
        intro rL rM c hmem hrL hrM; by_contra hne; apply hstepC _ hmem
        simp only [compRightWrap, SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
          Set.mem_singleton_iff]
        have hnotc : cellToBits M K (grid u1 i) ∈ (notCellRegex M K c).lang :=
          (notCellRegex_lang M K c _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _,
            fun h => hne (cellToBits_injective h)⟩
        obtain ⟨uL0, huL0_no, huL0_eq⟩ := delim_take_noMarkGe (xs := (mkBs u0).take (S - 2)) hk
          (fun b hb => hmkBs_no u0 b (List.mem_of_mem_take hb))
        obtain ⟨uL1, huL1_no, huL1_eq⟩ := delim_take_noMarkGe (xs := (mkBs u1).take (S - 1)) hk
          (fun b hb => hmkBs_no u1 b (List.mem_of_mem_take hb))
        have hsp0 : mkBs u0 = (mkBs u0).take (S - 2) ++ [addrF iL ++ cellToBits M K (grid u0 iL),
            addrF i ++ cellToBits M K (grid u0 i)] := by
          have h1 : (mkBs u0).take S = mkBs u0 := List.take_of_length_le (by simp [mkBs])
          rw [show S = (S - 2 + 1) + 1 by omega, List.take_succ_eq_append_getElem (by simp [mkBs]; omega),
            List.take_succ_eq_append_getElem (by simp [mkBs]; omega)] at h1
          have heL : (mkBs u0)[S - 2]'(by simp [mkBs]; omega) = addrF iL ++ cellToBits M K (grid u0 iL) := by
            simp only [mkBs, iL, List.getElem_map, List.getElem_finRange]; rfl
          have heM : (mkBs u0)[S - 2 + 1]'(by simp [mkBs]; omega) = addrF i ++ cellToBits M K (grid u0 i) := by
            have hidx : ∀ (h1 : (List.finRange S).length = S) (h2 : S - 2 + 1 < (List.finRange S).length),
                Fin.cast h1 ⟨S - 2 + 1, h2⟩ = i := fun _ _ => Fin.ext (by simp; omega)
            simp only [mkBs, List.getElem_map, List.getElem_finRange]; rw [hidx]
          rw [heL, heM] at h1; simpa [List.append_assoc] using h1.symm
        have hsp1 : mkBs u1 = (mkBs u1).take (S - 1) ++ [addrF i ++ cellToBits M K (grid u1 i)] := by
          have h1 : (mkBs u1).take S = mkBs u1 := List.take_of_length_le (by simp [mkBs])
          rw [show S = (S - 1) + 1 by omega, List.take_succ_eq_append_getElem (by simp [mkBs]; omega)] at h1
          have heM : (mkBs u1)[S - 1]'(by simp [mkBs]; omega) = addrF i ++ cellToBits M K (grid u1 i) := by
            have hidx : ∀ (h1 : (List.finRange S).length = S) (h2 : S - 1 < (List.finRange S).length),
                Fin.cast h1 ⟨S - 1, h2⟩ = i := fun _ _ => Fin.ext (by simp; omega)
            simp only [mkBs, List.getElem_map, List.getElem_finRange]; rw [hidx]
          rw [heM] at h1; exact h1.symm
        refine ⟨preW, _, trivial, ⟨[.mark ⟨k' + 2, hk1⟩], _, rfl, ⟨uL0, _, huL0_no,
          ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨addrF iL, _, haddr_no iL, ⟨_, _, hrL,
            ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨addrF i, _, haddr_no i, ⟨_, _, hrM,
              ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨[.mark ⟨k' + 2, hk1⟩], _, rfl, ⟨uL1, _, huL1_no,
                ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨addrF i, _, haddr_no i, ⟨_, _, hnotc,
                  ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨[.mark ⟨k' + 2, hk1⟩], postW, rfl, trivial, rfl⟩,
                  rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [hw_rows, hsplitW, hmkBs_fr u0, hmkBs_fr u1]
        conv_rhs => rw [hsp0, hsp1, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
          List.flatMap_cons, List.flatMap_nil, List.append_nil,
          ← List.append_assoc [SM73Alpha.mark ⟨k' + 1, hk⟩], huL0_eq,
          ← List.append_assoc [SM73Alpha.mark ⟨k' + 1, hk⟩], huL1_eq]
        simp [List.append_assoc]
      by_cases hhi : C.head = i
      · have h1 : decide (i.val = 0) = false := decide_eq_false hi0
        have h2 : decide (i.val + 1 = S) = true := decide_eq_true hiS; rw [hcases.1 hhi, h1, h2]
        exact hfireR _ _ _ (by
            simp only [compStepSuccClauses, List.mem_append]; left; left; right; left; right
            exact List.mem_flatMap.mpr ⟨C.state, List.mem_finRange _,
              List.mem_map.mpr ⟨C.tape i, (C.tape i).mem_all, rfl⟩⟩)
          ((bitsLen_lang K (wCell M) _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _⟩)
          (by rw [hprev' i]; simp [K, configCell, hhi, cellRegex, SFRegex.exactWord_lang])
      · by_cases hL : C.head = iL
        · rw [hcases.2.1 (by omega) (by simpa [iL, show i.val - 1 = S - 2 by omega] using hL)]
          exact hfireR _ _ _ (by
              simp only [compStepSuccClauses, List.mem_append]; left; left; right; right
              exact List.mem_flatMap.mpr ⟨C.state, List.mem_finRange _, List.mem_flatMap.mpr
                ⟨C.tape C.head, (C.tape C.head).mem_all, List.mem_map.mpr ⟨C.tape i, (C.tape i).mem_all, rfl⟩⟩⟩)
            (by rw [hprev' iL]; simp [K, configCell, hL, cellRegex, SFRegex.exactWord_lang])
            (by rw [hprev' i]; simp [K, configCell, hhi, cellRegex, SFRegex.exactWord_lang])
        · rw [hcases.2.2.2 hhi (fun _ he => hL (Fin.ext (by dsimp [iL]; omega))) (by omega)]
          exact hfireR _ _ _ (by
              simp only [compStepSuccClauses, List.mem_append]; left; left; right; left; left
              exact List.mem_map.mpr ⟨C.tape i, (C.tape i).mem_all, rfl⟩)
            ((noHeadRegex_cell_iff M K _).mpr (by rw [hprev' iL]; simp [configCell, hL]))
            (by rw [hprev' i]; simp [K, configCell, hhi, cellRegex, SFRegex.exactWord_lang])
    · have hi_pos : 0 < i.val := (by omega); have hi_lt : i.val + 1 < S := (by omega)
      let iL : Fin S := ⟨i.val - 1, by omega⟩; let iR : Fin S := ⟨i.val + 1, hi_lt⟩
      have hfireI : ∀ (rL rM rR : SFRegex (SM73Alpha K)) (c : TapeCell M)
          (sides : List (SFRegex (SM73Alpha K))),
          compIntWrap M m k' rL sides ∈ compStepSuccClauses M m k' →
          compSide k' rM rR (notCellRegex M K c) ∈ sides →
          cellToBits M K (grid u0 iL) ∈ rL.lang → cellToBits M K (grid u0 i) ∈ rM.lang →
          cellToBits M K (grid u0 iR) ∈ rR.lang → grid u1 i = c := by
        intro rL rM rR c sides hmem hsd hrL hrM hrR; by_contra hne; apply hstepC _ hmem
        simp only [compIntWrap, SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
          Set.mem_singleton_iff, SFRegex.sfInter_lang, Set.mem_inter_iff]
        have hnotc : cellToBits M K (grid u1 i) ∈ (notCellRegex M K c).lang :=
          (notCellRegex_lang M K c _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _,
            fun h => hne (cellToBits_injective h)⟩
        obtain ⟨uL0, huL0_no, huL0_eq⟩ := delim_take_noMarkGe (xs := (mkBs u0).take (i.val - 1)) hk
          (fun b hb => hmkBs_no u0 b (List.mem_of_mem_take hb))
        obtain ⟨uL1, huL1_no, huL1_eq⟩ := delim_take_noMarkGe (xs := (mkBs u1).take i.val) hk
          (fun b hb => hmkBs_no u1 b (List.mem_of_mem_take hb))
        let vR0 := ((mkBs u0).drop (i.val + 2)).flatMap (· ++ [.mark ⟨k' + 1, hk⟩])
        let vR1 := ((mkBs u1).drop (i.val + 1)).flatMap (· ++ [.mark ⟨k' + 1, hk⟩])
        have hvR0 : vR0 ∈ (noMarkGe K (k' + 2)).lang :=
          flatMap_mem_noMarkGe_succ hk (fun b hb => hmkBs_no u0 b (List.mem_of_mem_drop hb))
        have hvR1 : vR1 ∈ (noMarkGe K (k' + 2)).lang :=
          flatMap_mem_noMarkGe_succ hk (fun b hb => hmkBs_no u1 b (List.mem_of_mem_drop hb))
        let mid_sep := cellToBits M K (grid u0 i) ++ [.mark ⟨k' + 1, hk⟩] ++
          addrF iR ++ cellToBits M K (grid u0 iR) ++ [.mark ⟨k' + 1, hk⟩] ++ vR0 ++
          [.mark ⟨k' + 2, hk1⟩] ++ uL1 ++ [.mark ⟨k' + 1, hk⟩]
        have hgood : GoodMidSep K (k' + 1) mid_sep :=
          ⟨cellToBits M K (grid u0 i), ⟨k' + 1, hk⟩, ⟨k' + 1, hk⟩,
            addrF iR ++ cellToBits M K (grid u0 iR) ++ [.mark ⟨k' + 1, hk⟩] ++ vR0 ++
              [.mark ⟨k' + 2, hk1⟩] ++ uL1 ++ [.mark ⟨k' + 1, hk⟩],
            cellToBits_bits M K _, le_refl _, le_refl _, (by simp [mid_sep, List.append_assoc]),
            (by simpa [mid_sep, List.append_assoc] using getLast?_append_singleton
                  (cellToBits M K (grid u0 i) ++ [SM73Alpha.mark ⟨k' + 1, hk⟩] ++ addrF iR ++
                    cellToBits M K (grid u0 iR) ++ [SM73Alpha.mark ⟨k' + 1, hk⟩] ++ vR0 ++
                    [SM73Alpha.mark ⟨k' + 2, hk1⟩] ++ uL1) (SM73Alpha.mark ⟨k' + 1, hk⟩))⟩
        have hsame : addrF i ++ mid_sep ++ addrF i ∈ (Same K m k' hk').lang :=
          (Same_lang_iff hk' hm (fun p => pairBits_valid K _) (fun p => pairBits_valid K _) hgood).mpr rfl
        have hside_m : addrF i ++ mid_sep ++ addrF i ++ cellToBits M K (grid u1 i) ∈
            (SFRegex.unionList sides).lang := by
          rw [SFRegex.mem_unionList_lang]; refine ⟨_, hsd, ?_⟩
          simp only [compSide, SFRegex.lang, mem_langConcat, Set.mem_singleton_iff]
          exact ⟨addrF i, _, haddr_no i, ⟨_, _, hrM, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl,
            ⟨addrF iR, _, haddr_no iR, ⟨_, _, hrR, ⟨[.mark ⟨k' + 1, hk⟩], _, rfl,
              ⟨vR0, _, hvR0, ⟨[.mark ⟨k' + 2, hk1⟩], _, rfl, ⟨uL1, _, huL1_no,
                ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨addrF i, _, haddr_no i, hnotc, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
              rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, by simp [mid_sep, List.append_assoc]⟩
        have hsp0 : mkBs u0 = (mkBs u0).take (i.val - 1) ++
            [addrF iL ++ cellToBits M K (grid u0 iL), addrF i ++ cellToBits M K (grid u0 i),
             addrF iR ++ cellToBits M K (grid u0 iR)] ++ (mkBs u0).drop (i.val + 2) := by
          have h1 := List.take_append_drop (i.val + 2) (mkBs u0)
          have ht3 : (mkBs u0).take (i.val + 2) = (mkBs u0).take (i.val - 1) ++
              [(mkBs u0)[i.val - 1]'(by simp [mkBs]; omega),
               (mkBs u0)[i.val]'(by simp [mkBs]; exact hiLt),
               (mkBs u0)[i.val + 1]'(by simp [mkBs]; omega)] := by
            have ht2 : (mkBs u0).take (i.val + 2) =
                (mkBs u0).take (i.val + 1) ++ [(mkBs u0)[i.val + 1]'(by simp [mkBs]; omega)] :=
              List.take_succ_eq_append_getElem (i := i.val + 1) (by simp [mkBs]; omega)
            have ht1' : (mkBs u0).take (i.val + 1) =
                (mkBs u0).take i.val ++ [(mkBs u0)[i.val]'(by simp [mkBs]; exact hiLt)] :=
              List.take_succ_eq_append_getElem (i := i.val) (by simp [mkBs]; exact hiLt)
            have ht1 : (mkBs u0).take i.val =
                (mkBs u0).take (i.val - 1) ++ [(mkBs u0)[i.val - 1]'(by simp [mkBs]; omega)] := by
              have hi_eq1 : i.val = (i.val - 1) + 1 := by omega
              conv_lhs => rw [hi_eq1]
              exact List.take_succ_eq_append_getElem (i := i.val - 1) (by simp [mkBs]; omega)
            rw [ht2, ht1', ht1]; simp only [List.append_assoc, List.cons_append, List.nil_append]
          have heL : (mkBs u0)[i.val - 1]'(by simp [mkBs]; omega) = addrF iL ++ cellToBits M K (grid u0 iL) := by
            simp only [mkBs, iL, List.getElem_map, List.getElem_finRange]; rfl
          have heM : (mkBs u0)[i.val]'(by simp [mkBs]; exact hiLt) = addrF i ++ cellToBits M K (grid u0 i) := by
            have hidx : ∀ (h1 : (List.finRange S).length = S) (h2 : i.val < (List.finRange S).length),
                Fin.cast h1 ⟨i.val, h2⟩ = i := fun _ _ => Fin.ext (by simp)
            simp only [mkBs, List.getElem_map, List.getElem_finRange]; rw [hidx]
          have heR : (mkBs u0)[i.val + 1]'(by simp [mkBs]; omega) = addrF iR ++ cellToBits M K (grid u0 iR) := by
            simp only [mkBs, iR, List.getElem_map, List.getElem_finRange]; rfl
          rw [ht3, heL, heM, heR] at h1; simpa [List.append_assoc] using h1.symm
        have hsp1 : mkBs u1 = (mkBs u1).take i.val ++
            [addrF i ++ cellToBits M K (grid u1 i)] ++ (mkBs u1).drop (i.val + 1) := by
          have h1 := List.take_append_drop (i.val + 1) (mkBs u1)
          rw [List.take_succ_eq_append_getElem (by simp [mkBs]; exact hiLt)] at h1
          have heM : (mkBs u1)[i.val]'(by simp [mkBs]; exact hiLt) = addrF i ++ cellToBits M K (grid u1 i) := by
            have hidx : ∀ (h1 : (List.finRange S).length = S) (h2 : i.val < (List.finRange S).length),
                Fin.cast h1 ⟨i.val, h2⟩ = i := fun _ _ => Fin.ext (by simp)
            simp only [mkBs, List.getElem_map, List.getElem_finRange]; rw [hidx]
          rw [heM] at h1; simpa [List.append_assoc] using h1.symm
        refine ⟨preW, _, trivial, ⟨[.mark ⟨k' + 2, hk1⟩], _, rfl, ⟨uL0, _, huL0_no,
          ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨addrF iL, _, haddr_no iL, ⟨_, _, hrL,
            ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨_, _, ⟨⟨_, _, hsame,
              (bitsLen_lang K (wCell M) _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _⟩, rfl⟩, hside_m⟩,
              ⟨[.mark ⟨k' + 1, hk⟩], _, rfl, ⟨vR1, _, hvR1,
                ⟨[.mark ⟨k' + 2, hk1⟩], postW, rfl, trivial, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
          rfl⟩, rfl⟩, rfl⟩, ?_⟩
        rw [hw_rows, hsplitW, hmkBs_fr u0, hmkBs_fr u1]
        conv_rhs => rw [hsp0, hsp1, List.flatMap_append, List.flatMap_append, List.flatMap_append,
          List.flatMap_append, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, ← List.append_assoc [SM73Alpha.mark ⟨k' + 1, hk⟩],
          ← List.append_assoc [SM73Alpha.mark ⟨k' + 1, hk⟩], huL0_eq,
          ← List.append_assoc [SM73Alpha.mark ⟨k' + 1, hk⟩],
          ← List.append_assoc [SM73Alpha.mark ⟨k' + 1, hk⟩], huL1_eq]
        simp [mid_sep, vR0, vR1, List.append_assoc]
      by_cases hhi : C.head = i
      · have h1 : decide (i.val = 0) = false := decide_eq_false hi0
        have h2 : decide (i.val + 1 = S) = false := decide_eq_false hiS; rw [hcases.1 hhi, h1, h2]
        exact hfireI _ _ _ _ _ (by
            simp only [compStepSuccClauses, List.mem_append, List.mem_cons]; left; right; right; left; rfl)
          (List.mem_flatMap.mpr ⟨C.state, List.mem_finRange _,
            List.mem_map.mpr ⟨C.tape i, (C.tape i).mem_all, rfl⟩⟩)
          ((bitsLen_lang K (wCell M) _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _⟩)
          (by rw [hprev' i]; simp [K, configCell, hhi, cellRegex, SFRegex.exactWord_lang])
          ((bitsLen_lang K (wCell M) _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _⟩)
      · by_cases hL : C.head = iL
        · rw [hcases.2.1 hi_pos hL]
          exact hfireI _ _ _ _ _ (by
              simp only [compStepSuccClauses, List.mem_append]; right
              exact List.mem_flatMap.mpr ⟨C.state, List.mem_finRange _,
                List.mem_map.mpr ⟨C.tape C.head, (C.tape C.head).mem_all, rfl⟩⟩)
            (List.mem_map.mpr ⟨C.tape i, (C.tape i).mem_all, rfl⟩)
            (by rw [hprev' iL]; simp [K, configCell, hL, cellRegex, SFRegex.exactWord_lang])
            (by rw [hprev' i]; simp [K, configCell, hhi, cellRegex, SFRegex.exactWord_lang])
            ((bitsLen_lang K (wCell M) _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _⟩)
        · by_cases hR : C.head = iR
          · rw [hcases.2.2.1 hi_lt hR]
            exact hfireI (bitsLen K (wCell M)) (cellRegex M K (none, C.tape i))
              (cellRegex M K (some C.state, C.tape C.head)) _ _ (by
                simp only [compStepSuccClauses, List.mem_append, List.mem_cons]; left; right; right; right; left; rfl)
              (List.mem_flatMap.mpr ⟨C.state, List.mem_finRange _, List.mem_flatMap.mpr
                ⟨C.tape C.head, (C.tape C.head).mem_all, List.mem_map.mpr ⟨C.tape i, (C.tape i).mem_all, rfl⟩⟩⟩)
              ((bitsLen_lang K (wCell M) _).mpr ⟨cellToBits_length M K _, cellToBits_bits M K _⟩)
              (by rw [hprev' i]; simp [K, configCell, hhi, cellRegex, SFRegex.exactWord_lang])
              (by rw [hprev' iR]; simp [K, configCell, hR, cellRegex, SFRegex.exactWord_lang])
          · rw [hcases.2.2.2 hhi (fun _ he => hL (Fin.ext he)) (fun _ he => hR (Fin.ext he))]
            exact hfireI _ _ _ _ _ (by
                simp only [compStepSuccClauses, List.mem_append, List.mem_cons]; left; right; left; rfl)
              (List.mem_map.mpr ⟨C.tape i, (C.tape i).mem_all, rfl⟩)
              ((noHeadRegex_cell_iff M K _).mpr (by rw [hprev' iL]; simp [configCell, hL]))
              (by rw [hprev' i]; simp [K, configCell, hhi, cellRegex, SFRegex.exactWord_lang])
              ((noHeadRegex_cell_iff M K _).mpr (by rw [hprev' iR]; simp [configCell, hR]))
private theorem not_mem_compDefectClauses_implies_accepts (M : SM73TM) (x : List Bool) (k' : ℕ)
    {w0 : List (SM73Alpha (k' + 3))} (hw : w0 ∉ (nonAcceptingCompRegexWith M x k').lang) :
    M.acceptsInSpace x (tower (k' + 1) (max 1 x.length)) (tower_pos (Nat.le_max_left 1 x.length)) := by
  let K := k' + 3; let m := max 1 x.length; let S := tower (k' + 1) m
  have hm : 1 ≤ m := Nat.le_max_left 1 x.length; have hS : 0 < S := tower_pos hm
  have hk' : k' < K := (by omega); have hk : k' + 1 < K := (by omega); have hk1 : k' + 2 < K := (by omega)
  have hcl : ∀ e ∈ compDefectClauses M x k', w0 ∉ e.lang := fun e he hm' =>
    hw ((SFRegex.mem_unionList_lang).mpr ⟨e, he, hm'⟩)
  have hbadEnds := hcl _ (List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self))
  have hbadRow := hcl _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
  have hlastC := hcl _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
  have hinitC : ∀ e ∈ compInitClauses M x k', w0 ∉ e.lang := fun e he =>
    hcl e (List.mem_append_left _ (List.mem_append_right _ he))
  have hstepC : ∀ e ∈ compStepSuccClauses M m k', w0 ∉ e.lang := fun e he =>
    hcl e (List.mem_append_right _ he)
  simp only [SFRegex.lang, Set.mem_compl_iff, not_not, mem_langConcat, Set.mem_singleton_iff,
    SFRegex.sigmaStar_lang, Set.mem_univ] at hbadEnds
  obtain ⟨_, _, rfl, ⟨mid, _, _, rfl, rfl⟩, rfl⟩ := hbadEnds
  obtain ⟨rows, hrows_ne, hrows_not, hw_rows⟩ := delim_blocks_of_head_last (SM73Alpha.mark ⟨k' + 2, hk1⟩)
    (show [SM73Alpha.mark ⟨k' + 2, hk1⟩] ++ (mid ++ [SM73Alpha.mark ⟨k' + 2, hk1⟩]) =
      [SM73Alpha.mark ⟨k' + 2, hk1⟩] ++ mid ++ [SM73Alpha.mark ⟨k' + 2, hk1⟩] by simp)
  have hpos_rows : 0 < rows.length := List.length_pos_of_ne_nil hrows_ne
  let addrF (q : Fin S) : List (SM73Alpha K) :=
    frame K m k' hk' (fun p => pairBits (addrBits (tower k' m) q.val p.val))
  have haddr_no : ∀ q, addrF q ∈ (noMarkGe K (k' + 1)).lang := fun q =>
    frame_mem_noMarkGe_succ hk' (fun p c hc => (pairBits_valid K _).2 c hc)
  have hrow_good : ∀ r ∈ rows, ∃ f : Fin S → TapeCell M,
      r = frame K m (k' + 1) hk (fun i => cellToBits M K (f i)) := by
    intro r hr; have hr_no : r ∈ (noMarkGe K (k' + 2)).lang := mem_noMarkGe_top.mpr (hrows_not r hr)
    have hr_not : r ∉ (badFrameRegex K m (k' + 1) hk (wCell M) (badCellRegex M K)).lang := by
      intro hbad; obtain ⟨pre, post, hsp⟩ := delim_block_mem_split (SM73Alpha.mark ⟨k' + 2, hk1⟩) hr
      apply hbadRow; simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
        Set.mem_singleton_iff, SFRegex.sfInter_lang, Set.mem_inter_iff]
      exact ⟨pre, _, trivial, ⟨[.mark ⟨k' + 2, hk1⟩], _, rfl, ⟨r, _, ⟨hr_no, hbad⟩,
        ⟨[.mark ⟨k' + 2, hk1⟩], post, rfl, trivial, rfl⟩, rfl⟩, rfl⟩, by rw [hw_rows, hsp]; simp [List.append_assoc]⟩
    obtain ⟨lf, hlf, rfl⟩ := (badFrameRegex_lang_iff hk hm (badCellRegex M K) r).mp hr_not
    have hcell : ∀ i, ∃ c : TapeCell M, lf i = cellToBits M K c := fun i =>
      (not_mem_badCellRegex_iff M K (lf i)).mp (hlf i).2.2
    choose f hf using hcell; exact ⟨f, congrArg (frame K m (k' + 1) hk) (funext hf)⟩
  have hgrid_ex : ∀ t : Fin rows.length, ∃ f : Fin S → TapeCell M,
      rows[t.val] = frame K m (k' + 1) hk (fun i => cellToBits M K (f i)) := fun t =>
    hrow_good rows[t.val] (List.getElem_mem _)
  choose grid hgrid using hgrid_ex
  have hall : ∀ (t : ℕ) (ht : t < rows.length), ∀ i, grid ⟨t, ht⟩ i = configCell (M.runConfig x S hS t) i := by
    intro t; induction t with
    | zero => intro _; exact comp_grid_row0_eq M x k' rows hpos_rows grid hgrid _ hw_rows hinitC
    | succ t ih =>
      intro ht; exact comp_grid_step_row M x k' rows grid hgrid _ hw_rows hstepC t ht (ih (Nat.lt_of_succ_lt ht))
  let tLast : Fin rows.length := ⟨rows.length - 1, Nat.sub_lt hpos_rows (by decide)⟩
  let bsLast : List (List (SM73Alpha K)) :=
    (List.finRange S).map (fun q => addrF q ++ cellToBits M K (grid tLast q))
  have hbsLast_no : ∀ b ∈ bsLast, b ∈ (noMarkGe K (k' + 1)).lang := fun b hb => by
    rcases List.mem_map.mp hb with ⟨q, _, rfl⟩
    exact noMarkGe_append (haddr_no q) (bits_mem_noMarkGe (cellToBits_bits M K _))
  have hbsLast_fr : rows[tLast.val] = [.mark ⟨k' + 1, hk⟩] ++ bsLast.flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) := by
    rw [hgrid tLast]; simp only [frame, bsLast, addrF, List.flatMap_map]; rfl
  have hlast_acc : rows[tLast.val] ∈ (SFRegex.sigmaStar.concat
      ((SFRegex.unionList (SM73TapeSym.all.map fun g => cellRegex M K (some M.qAccept, g))).concat
        ((SFRegex.char (.mark ⟨k' + 1, hk⟩)).concat .sigmaStar))).lang := by
    by_contra hno_acc; dsimp only [K] at hno_acc; apply hlastC; dsimp only [compLastRowClause]
    simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ, Set.mem_singleton_iff,
      SFRegex.sfInter_lang, Set.mem_inter_iff, Set.mem_compl_iff] at hno_acc ⊢
    obtain ⟨uPre, huPre, _⟩ := delim_cons_flatMap_eq_append (SM73Alpha.mark ⟨k' + 2, hk1⟩) rows.dropLast
    have hdl : rows = rows.dropLast ++ [rows[tLast.val]] := by
      simpa [tLast, List.getLast_eq_getElem hrows_ne] using (List.dropLast_append_getLast hrows_ne).symm
    refine ⟨uPre, _, trivial, ⟨[.mark ⟨k' + 2, hk1⟩], _, rfl,
      ⟨rows[tLast.val], [.mark ⟨k' + 2, hk1⟩],
        ⟨mem_noMarkGe_top.mpr (hrows_not _ (List.getElem_mem _)), hno_acc⟩, rfl, rfl⟩, rfl⟩, ?_⟩
    rw [hw_rows]; conv_rhs => rw [hdl, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      ← List.append_assoc [SM73Alpha.mark ⟨k' + 2, hk1⟩], huPre]
    simp [List.append_assoc]
  simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
    SFRegex.mem_unionList_lang, List.mem_map, Set.mem_singleton_iff] at hlast_acc
  obtain ⟨u, _, _, ⟨b, _, ⟨_, ⟨g, _, rfl⟩, hb⟩, ⟨_, v, rfl, _, rfl⟩, rfl⟩, heq⟩ := hlast_acc
  rw [cellRegex, SFRegex.exactWord_lang, Set.mem_singleton_iff] at hb; subst hb
  have hb_no : SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ cellToBits M K (some M.qAccept, g) := fun hm0 => by
    rcases cellToBits_bits M K _ _ hm0 with h | h <;> cases h
  obtain ⟨preL, _, _, pL, hbsL_eq, hblkL, _, _⟩ := delim_block_suffix_at (SM73Alpha.mark ⟨k' + 1, hk⟩)
    (fun a ha => (noMarkGe_lang K (k' + 1) a).mp (hbsLast_no a ha) ⟨k' + 1, hk⟩ (le_refl _)) hb_no
    (by intro h0; have := congrArg List.length h0; rw [cellToBits_length] at this; simp [wCell, stateWidth] at this)
    (by rw [← hbsLast_fr]; simpa [List.append_assoc] using heq)
  have hltL : preL.length < S := by have hl := congrArg List.length hbsL_eq; simp [bsLast] at hl; omega
  let qL : Fin S := ⟨preL.length, hltL⟩
  have hgetL : bsLast[qL.val]? = some (pL ++ cellToBits M K (some M.qAccept, g)) := by
    dsimp [qL]; rw [hbsL_eq, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self, hblkL]; rfl
  have hceq := cellToBits_injective (frame_succ_block_eq (cellToBits_length M K _) hgetL).2
  rw [hall tLast.val tLast.isLt qL] at hceq; refine ⟨tLast.val, ?_⟩
  have hfst := congrArg Prod.fst hceq; simp only [configCell] at hfst
  split at hfst
  · exact Option.some.inj hfst.symm
  · cases hfst
private theorem compLeftWrap_match (M : SM73TM) (x : List Bool) (k' T : ℕ) (hS2 : 2 ≤ tower (k' + 1) (max 1 x.length))
    {r0 r1 rN : SFRegex (SM73Alpha (k' + 3))}
    (hr0 : ∀ b ∈ r0.lang, b.length = wCell M ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1)
    (hr1 : ∀ b ∈ r1.lang, b.length = wCell M ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1)
    (hrN : ∀ b ∈ rN.lang, b.length = wCell M ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1)
    (hm : compTrace M x k' T ∈ (compLeftWrap k' r0 r1 rN).lang) :
    ∃ t : ℕ, t + 1 ≤ T ∧
      cellToBits M (k' + 3) (configCell (M.runConfig x (tower (k' + 1) (max 1 x.length))
        (tower_pos (Nat.le_max_left 1 x.length)) t)
        ⟨0, tower_pos (Nat.le_max_left 1 x.length)⟩) ∈ r0.lang ∧
      cellToBits M (k' + 3) (configCell (M.runConfig x (tower (k' + 1) (max 1 x.length))
        (tower_pos (Nat.le_max_left 1 x.length)) t) ⟨1, hS2⟩) ∈ r1.lang ∧
      cellToBits M (k' + 3) (configCell (M.runConfig x (tower (k' + 1) (max 1 x.length))
        (tower_pos (Nat.le_max_left 1 x.length)) (t + 1))
        ⟨0, tower_pos (Nat.le_max_left 1 x.length)⟩) ∈ rN.lang := by
  let K := k' + 3; let m := max 1 x.length; let S := tower (k' + 1) m
  have hm1 : 1 ≤ m := Nat.le_max_left 1 x.length; have hS : 0 < S := tower_pos hm1; have hS2' : 2 ≤ S := hS2
  have hk' : k' < K := (by omega); have hk : k' + 1 < K := (by omega); have hk1 : k' + 2 < K := (by omega)
  let rowFn (t : ℕ) : List (SM73Alpha K) :=
    frame K m (k' + 1) hk fun i => cellToBits M K (configCell (M.runConfig x S hS t) i)
  let rows := (List.range (T + 1)).map rowFn
  have hrows_no : ∀ r ∈ rows, SM73Alpha.mark ⟨k' + 2, hk1⟩ ∉ r := fun r hr => by
    rcases List.mem_map.mp hr with ⟨t, _, rfl⟩
    exact mem_noMarkGe_top.mp (frame_mem_noMarkGe_succ hk fun i => cellToBits_bits M K _)
  simp only [compLeftWrap, SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
    Set.mem_singleton_iff] at hm
  obtain ⟨u, _, _, ⟨_, _, rfl, ⟨_, _, rfl, ⟨a0, _, ha0, ⟨b0, _, hb0, ⟨_, _, rfl, ⟨a1, _, ha1,
    ⟨b1, _, hb1, ⟨_, _, rfl, ⟨v0, _, hv0, ⟨_, _, rfl, ⟨_, _, rfl, ⟨aN, _, haN, ⟨bN, _, hbN,
      ⟨_, _, rfl, ⟨v1, _, hv1, ⟨_, v, rfl, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, heq⟩ := hm
  let rowA := [.mark ⟨k' + 1, hk⟩] ++ a0 ++ b0 ++ [.mark ⟨k' + 1, hk⟩] ++ a1 ++ b1 ++ [.mark ⟨k' + 1, hk⟩] ++ v0
  let rowB := [.mark ⟨k' + 1, hk⟩] ++ aN ++ bN ++ [.mark ⟨k' + 1, hk⟩] ++ v1
  have hrowA_no : SM73Alpha.mark ⟨k' + 2, hk1⟩ ∉ rowA :=
    mem_noMarkGe_top.mp (noMarkGe_append (noMarkGe_append (noMarkGe_append (noMarkGe_append
      (noMarkGe_append (noMarkGe_append (noMarkGe_append (mark_lt_mem_noMarkGe hk (by omega))
        (noMarkGe_mono (Nat.le_succ _) ha0))
        (bits_mem_noMarkGe (hr0 _ hb0).2)) (mark_lt_mem_noMarkGe hk (by omega))) (noMarkGe_mono (Nat.le_succ _) ha1))
        (bits_mem_noMarkGe (hr1 _ hb1).2)) (mark_lt_mem_noMarkGe hk (by omega))) hv0)
  have hrowB_no : SM73Alpha.mark ⟨k' + 2, hk1⟩ ∉ rowB :=
    mem_noMarkGe_top.mp (noMarkGe_append (noMarkGe_append (noMarkGe_append (noMarkGe_append
      (mark_lt_mem_noMarkGe hk (by omega))
      (noMarkGe_mono (Nat.le_succ _) haN)) (bits_mem_noMarkGe (hrN _ hbN).2))
      (mark_lt_mem_noMarkGe hk (by omega))) hv1)
  obtain ⟨preR, postR, hrows_eq, _, _⟩ := delim_split_adj_subblocks (SM73Alpha.mark ⟨k' + 2, hk1⟩) hrows_no
    hrowA_no hrowB_no (show u ++ [.mark ⟨k' + 2, hk1⟩] ++ rowA ++ [.mark ⟨k' + 2, hk1⟩] ++ rowB ++
      [.mark ⟨k' + 2, hk1⟩] ++ v = [.mark ⟨k' + 2, hk1⟩] ++ rows.flatMap (· ++ [.mark ⟨k' + 2, hk1⟩]) by
        simpa [compTrace, rows, rowFn, rowA, rowB, K, m, S, List.append_assoc] using heq)
  have ht_lt : preR.length + 1 < T + 1 := by
    have := congrArg List.length hrows_eq; simp [rows] at this; omega
  have hgetA : rows[preR.length]? = some rowA := by
    rw [hrows_eq, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  have hgetB : rows[preR.length + 1]? = some rowB := by
    rw [hrows_eq, List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
      show preR.length + 1 - preR.length = 1 by omega]; rfl
  have hrowA_eq : rowA = rowFn preR.length := range_map_getElem?_eq rowFn (by omega) hgetA
  have hrowB_eq : rowB = rowFn (preR.length + 1) := range_map_getElem?_eq rowFn ht_lt hgetB
  let mkB (t : ℕ) : List (List (SM73Alpha K)) := (List.finRange S).map fun j =>
    frame K m k' hk' (fun p => pairBits (addrBits (tower k' m) j.val p.val)) ++
      cellToBits M K (configCell (M.runConfig x S hS t) j)
  have hmkB_no : ∀ t b, b ∈ mkB t → SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ b := fun t b hb => by
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    exact noMark_not_mark_self hk (frame_mem_noMarkGe_succ hk' fun p c hc => (pairBits_valid K _).2 c hc)
      (cellToBits_bits M K _)
  have hmkB_fr : ∀ t, rowFn t = [.mark ⟨k' + 1, hk⟩] ++ (mkB t).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) :=
    fun t => by simp only [rowFn, frame, mkB, List.flatMap_map]; rfl
  obtain ⟨preA, _, hA_eq, hpreA, _⟩ := delim_split_adj_subblocks (SM73Alpha.mark ⟨k' + 1, hk⟩)
    (hmkB_no preR.length) (noMark_not_mark_self hk ha0 (hr0 _ hb0).2) (noMark_not_mark_self hk ha1 (hr1 _ hb1).2)
    (show [] ++ [.mark ⟨k' + 1, hk⟩] ++ (a0 ++ b0) ++ [.mark ⟨k' + 1, hk⟩] ++ (a1 ++ b1) ++
      [.mark ⟨k' + 1, hk⟩] ++ v0 = [.mark ⟨k' + 1, hk⟩] ++ (mkB preR.length).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) by
        rw [← hmkB_fr, ← hrowA_eq]; simp [rowA, List.append_assoc])
  have hpreA0 : preA = [] := by
    cases preA with
    | nil => rfl
    | cons _ _ => simp [List.flatMap_cons] at hpreA
  subst hpreA0
  have h0eq : (mkB preR.length)[0]? = some (a0 ++ b0) := by rw [hA_eq]; rfl
  have h1eq : (mkB preR.length)[1]? = some (a1 ++ b1) := by rw [hA_eq]; rfl
  have hb0_eq := (frame_succ_block_eq (q := ⟨0, hS⟩) (hr0 _ hb0).1 h0eq).2
  have hb1_eq := (frame_succ_block_eq (q := ⟨1, by omega⟩) (hr1 _ hb1).1 h1eq).2
  have hB_cons : (mkB (preR.length + 1)) = (mkB (preR.length + 1))[0]'(by simp [mkB, hS]) ::
      (mkB (preR.length + 1)).drop 1 := by
    simpa using (List.getElem_cons_drop (as := mkB (preR.length + 1)) (i := 0) (by simp [mkB, hS])).symm
  have hB_eq' : (aN ++ bN) ++ [.mark ⟨k' + 1, hk⟩] ++ v1 =
      (mkB (preR.length + 1))[0]'(by simp [mkB, hS]) ++ [.mark ⟨k' + 1, hk⟩] ++
        ((mkB (preR.length + 1)).drop 1).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) := by
    have h1 := hrowB_eq; rw [hmkB_fr] at h1; conv_rhs at h1 => rw [hB_cons, List.flatMap_cons]
    simp only [rowB, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h1
    simpa [List.append_assoc] using h1
  have hN0 := (delim_prefix_unique (SM73Alpha.mark ⟨k' + 1, hk⟩) (noMark_not_mark_self hk haN (hrN _ hbN).2)
    (hmkB_no (preR.length + 1) _ (List.getElem_mem _)) (by simpa [List.append_assoc] using hB_eq')).1
  have hNeq : (mkB (preR.length + 1))[0]? = some (aN ++ bN) := by
    rw [List.getElem?_eq_getElem (by simp [mkB, hS]), ← hN0]
  have hbN_eq := (frame_succ_block_eq (q := ⟨0, hS⟩) (hrN _ hbN).1 hNeq).2
  exact ⟨preR.length, (by omega), hb0_eq ▸ hb0, hb1_eq ▸ hb1, hbN_eq ▸ hbN⟩
private theorem compRightWrap_match (M : SM73TM) (x : List Bool) (k' T : ℕ)
    (hS2 : 2 ≤ tower (k' + 1) (max 1 x.length))
    {rL rM rN : SFRegex (SM73Alpha (k' + 3))}
    (hrL : ∀ b ∈ rL.lang, b.length = wCell M ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1)
    (hrM : ∀ b ∈ rM.lang, b.length = wCell M ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1)
    (hrN : ∀ b ∈ rN.lang, b.length = wCell M ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1)
    (hm : compTrace M x k' T ∈ (compRightWrap k' rL rM rN).lang) :
    ∃ t : ℕ, t + 1 ≤ T ∧
      cellToBits M (k' + 3) (configCell (M.runConfig x (tower (k' + 1) (max 1 x.length))
        (tower_pos (Nat.le_max_left 1 x.length)) t) ⟨tower (k' + 1) (max 1 x.length) - 2, by omega⟩) ∈ rL.lang ∧
      cellToBits M (k' + 3) (configCell (M.runConfig x (tower (k' + 1) (max 1 x.length))
        (tower_pos (Nat.le_max_left 1 x.length)) t) ⟨tower (k' + 1) (max 1 x.length) - 1, by omega⟩) ∈ rM.lang ∧
      cellToBits M (k' + 3) (configCell (M.runConfig x (tower (k' + 1) (max 1 x.length))
        (tower_pos (Nat.le_max_left 1 x.length)) (t + 1)) ⟨tower (k' + 1) (max 1 x.length) - 1, by omega⟩) ∈ rN.lang
          := by
  let K := k' + 3; let m := max 1 x.length; let S := tower (k' + 1) m
  have hm1 : 1 ≤ m := Nat.le_max_left 1 x.length; have hS : 0 < S := tower_pos hm1; have hS2' : 2 ≤ S := hS2
  have hk' : k' < K := (by omega); have hk : k' + 1 < K := (by omega); have hk1 : k' + 2 < K := (by omega)
  let rowFn (t : ℕ) : List (SM73Alpha K) :=
    frame K m (k' + 1) hk fun i => cellToBits M K (configCell (M.runConfig x S hS t) i)
  let rows := (List.range (T + 1)).map rowFn
  have hrows_no : ∀ r ∈ rows, SM73Alpha.mark ⟨k' + 2, hk1⟩ ∉ r := fun r hr => by
    rcases List.mem_map.mp hr with ⟨t, _, rfl⟩
    exact mem_noMarkGe_top.mp (frame_mem_noMarkGe_succ hk fun i => cellToBits_bits M K _)
  simp only [compRightWrap, SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
    Set.mem_singleton_iff] at hm
  obtain ⟨u, _, _, ⟨_, _, rfl, ⟨uL0, _, huL0, ⟨_, _, rfl, ⟨aL, _, haL, ⟨bL, _, hbL, ⟨_, _, rfl,
    ⟨aM, _, haM, ⟨bM, _, hbM, ⟨_, _, rfl, ⟨_, _, rfl, ⟨uL1, _, huL1, ⟨_, _, rfl, ⟨aN, _, haN,
      ⟨bN, _, hbN, ⟨_, _, rfl, ⟨_, v, rfl, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩,
    rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, heq⟩ := hm
  let rowA := uL0 ++ [.mark ⟨k' + 1, hk⟩] ++ aL ++ bL ++ [.mark ⟨k' + 1, hk⟩] ++ aM ++ bM ++ [.mark ⟨k' + 1, hk⟩]
  let rowB := uL1 ++ [.mark ⟨k' + 1, hk⟩] ++ aN ++ bN ++ [.mark ⟨k' + 1, hk⟩]
  have hrowA_no : SM73Alpha.mark ⟨k' + 2, hk1⟩ ∉ rowA :=
    mem_noMarkGe_top.mp (noMarkGe_append (noMarkGe_append (noMarkGe_append (noMarkGe_append
      (noMarkGe_append (noMarkGe_append (noMarkGe_append huL0 (mark_lt_mem_noMarkGe hk (by omega)))
        (noMarkGe_mono (Nat.le_succ _) haL))
        (bits_mem_noMarkGe (hrL _ hbL).2)) (mark_lt_mem_noMarkGe hk (by omega))) (noMarkGe_mono (Nat.le_succ _) haM))
        (bits_mem_noMarkGe (hrM _ hbM).2)) (mark_lt_mem_noMarkGe hk (by omega)))
  have hrowB_no : SM73Alpha.mark ⟨k' + 2, hk1⟩ ∉ rowB :=
    mem_noMarkGe_top.mp (noMarkGe_append (noMarkGe_append (noMarkGe_append (noMarkGe_append huL1
      (mark_lt_mem_noMarkGe hk (by omega)))
      (noMarkGe_mono (Nat.le_succ _) haN)) (bits_mem_noMarkGe (hrN _ hbN).2)) (mark_lt_mem_noMarkGe hk (by omega)))
  obtain ⟨preR, postR, hrows_eq, _, _⟩ := delim_split_adj_subblocks (SM73Alpha.mark ⟨k' + 2, hk1⟩) hrows_no
    hrowA_no hrowB_no (show u ++ [.mark ⟨k' + 2, hk1⟩] ++ rowA ++ [.mark ⟨k' + 2, hk1⟩] ++ rowB ++
      [.mark ⟨k' + 2, hk1⟩] ++ v = [.mark ⟨k' + 2, hk1⟩] ++ rows.flatMap (· ++ [.mark ⟨k' + 2, hk1⟩]) by
        simpa [compTrace, rows, rowFn, rowA, rowB, K, m, S, List.append_assoc] using heq)
  have ht_lt : preR.length + 1 < T + 1 := by
    have := congrArg List.length hrows_eq; simp [rows] at this; omega
  have hgetA : rows[preR.length]? = some rowA := by
    rw [hrows_eq, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  have hgetB : rows[preR.length + 1]? = some rowB := by
    rw [hrows_eq, List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
      show preR.length + 1 - preR.length = 1 by omega]; rfl
  have hrowA_eq : rowA = rowFn preR.length := range_map_getElem?_eq rowFn (by omega) hgetA
  have hrowB_eq : rowB = rowFn (preR.length + 1) := range_map_getElem?_eq rowFn ht_lt hgetB
  let mkB (t : ℕ) : List (List (SM73Alpha K)) := (List.finRange S).map fun j =>
    frame K m k' hk' (fun p => pairBits (addrBits (tower k' m) j.val p.val)) ++
      cellToBits M K (configCell (M.runConfig x S hS t) j)
  have hmkB_no : ∀ t b, b ∈ mkB t → SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ b := fun t b hb => by
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    exact noMark_not_mark_self hk (frame_mem_noMarkGe_succ hk' fun p c hc => (pairBits_valid K _).2 c hc)
      (cellToBits_bits M K _)
  have hmkB_fr : ∀ t, rowFn t = [.mark ⟨k' + 1, hk⟩] ++ (mkB t).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) :=
    fun t => by simp only [rowFn, frame, mkB, List.flatMap_map]; rfl
  obtain ⟨preA, postA, hA_eq, _, hpostA⟩ := delim_split_adj_subblocks (SM73Alpha.mark ⟨k' + 1, hk⟩)
    (hmkB_no preR.length) (noMark_not_mark_self hk haL (hrL _ hbL).2) (noMark_not_mark_self hk haM (hrM _ hbM).2)
    (show uL0 ++ [.mark ⟨k' + 1, hk⟩] ++ (aL ++ bL) ++ [.mark ⟨k' + 1, hk⟩] ++ (aM ++ bM) ++
      [.mark ⟨k' + 1, hk⟩] ++ [] = [.mark ⟨k' + 1, hk⟩] ++ (mkB preR.length).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) by
        rw [← hmkB_fr, ← hrowA_eq]; simp [rowA, List.append_assoc])
  have hpostA0 : postA = [] := by
    cases postA with
    | nil => rfl
    | cons b bs =>
      have hlen := congrArg List.length hpostA; simp [List.flatMap_cons] at hlen
  subst hpostA0
  have hpreA_len : preA.length = S - 2 := by have := congrArg List.length hA_eq; simp [mkB] at this; omega
  have hLeq : (mkB preR.length)[S - 2]? = some (aL ++ bL) := by
    rw [hA_eq, ← hpreA_len, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  have hMeq : (mkB preR.length)[S - 1]? = some (aM ++ bM) := by
    rw [hA_eq, show S - 1 = preA.length + 1 by omega, List.append_assoc,
      List.getElem?_append_right (Nat.le_succ _), show preA.length + 1 - preA.length = 1 by omega]; rfl
  have hbL_eq := (frame_succ_block_eq (q := ⟨S - 2, by omega⟩) (hrL _ hbL).1 hLeq).2
  have hbM_eq := (frame_succ_block_eq (q := ⟨S - 1, by omega⟩) (hrM _ hbM).1 hMeq).2
  obtain ⟨preB, postB, hB_eq, _, hpostB⟩ := delim_split_subblock (SM73Alpha.mark ⟨k' + 1, hk⟩)
    (hmkB_no (preR.length + 1)) (noMark_not_mark_self hk haN (hrN _ hbN).2)
    (show uL1 ++ [.mark ⟨k' + 1, hk⟩] ++ (aN ++ bN) ++ [.mark ⟨k' + 1, hk⟩] ++ [] =
      [.mark ⟨k' + 1, hk⟩] ++ (mkB (preR.length + 1)).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) by
        rw [← hmkB_fr, ← hrowB_eq]; simp [rowB, List.append_assoc])
  have hpostB0 : postB = [] := by
    cases postB with
    | nil => rfl
    | cons b bs =>
      have hlen := congrArg List.length hpostB; simp [List.flatMap_cons] at hlen
  subst hpostB0
  have hpreB_len : preB.length = S - 1 := by have := congrArg List.length hB_eq; simp [mkB] at this; omega
  have hNeq : (mkB (preR.length + 1))[S - 1]? = some (aN ++ bN) := by
    rw [hB_eq, ← hpreB_len, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  have hbN_eq := (frame_succ_block_eq (q := ⟨S - 1, by omega⟩) (hrN _ hbN).1 hNeq).2
  exact ⟨preR.length, by omega, hbL_eq ▸ hbL, hbM_eq ▸ hbM, hbN_eq ▸ hbN⟩
private theorem compIntWrap_match (M : SM73TM) (x : List Bool) (k' T : ℕ)
    {rL : SFRegex (SM73Alpha (k' + 3))} {sides : List (SFRegex (SM73Alpha (k' + 3)))}
    (hrL : ∀ b ∈ rL.lang, b.length = wCell M ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1)
    (hsides : ∀ s ∈ sides, ∃ rM rR rN : SFRegex (SM73Alpha (k' + 3)), s = compSide k' rM rR rN ∧
      (∀ b ∈ rM.lang, b.length = wCell M ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1) ∧
      (∀ b ∈ rR.lang, b.length = wCell M ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1) ∧
      (∀ b ∈ rN.lang, b.length = wCell M ∧ ∀ c ∈ b, c = .b0 ∨ c = .b1))
    (hm : compTrace M x k' T ∈ (compIntWrap M (max 1 x.length) k' rL sides).lang) :
    ∃ t : ℕ, t + 1 ≤ T ∧
      let S := tower (k' + 1) (max 1 x.length); let hS := tower_pos (k := k' + 1) (Nat.le_max_left 1 x.length)
      ∃ (i : Fin S) (_ : 0 < i.val) (hiS : i.val + 1 < S),
        ∃ rM rR rN : SFRegex (SM73Alpha (k' + 3)), compSide k' rM rR rN ∈ sides ∧
          cellToBits M (k' + 3) (configCell (M.runConfig x S hS t)
            ⟨i.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.isLt⟩) ∈ rL.lang ∧
          cellToBits M (k' + 3) (configCell (M.runConfig x S hS t) i) ∈ rM.lang ∧
          cellToBits M (k' + 3) (configCell (M.runConfig x S hS t) ⟨i.val + 1, hiS⟩) ∈ rR.lang ∧
          cellToBits M (k' + 3) (configCell (M.runConfig x S hS (t + 1)) i) ∈ rN.lang := by
  let K := k' + 3; let m := max 1 x.length; let S := tower (k' + 1) m
  have hm1 : 1 ≤ m := Nat.le_max_left 1 x.length; have hS : 0 < S := tower_pos hm1
  have hk' : k' < K := (by omega); have hk : k' + 1 < K := (by omega); have hk1 : k' + 2 < K := (by omega)
  let rowFn (t : ℕ) : List (SM73Alpha K) :=
    frame K m (k' + 1) hk fun i => cellToBits M K (configCell (M.runConfig x S hS t) i)
  let rows := (List.range (T + 1)).map rowFn
  have hrows_no : ∀ r ∈ rows, SM73Alpha.mark ⟨k' + 2, hk1⟩ ∉ r := fun r hr => by
    rcases List.mem_map.mp hr with ⟨t, _, rfl⟩
    exact mem_noMarkGe_top.mp (frame_mem_noMarkGe_succ hk fun i => cellToBits_bits M K _)
  simp only [compIntWrap, SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
    Set.mem_singleton_iff, SFRegex.sfInter_lang, Set.mem_inter_iff] at hm
  obtain ⟨u, _, _, ⟨_, _, rfl, ⟨uL0, _, huL0, ⟨_, _, rfl, ⟨aL, _, haL, ⟨bL, _, hbL, ⟨_, _, rfl,
    ⟨midBlk, _, ⟨⟨smW, bTail, hsmW, hbTail, hmid_eq1⟩, hside_u⟩, ⟨_, _, rfl, ⟨vR1, _, hvR1,
      ⟨_, v, rfl, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, heq⟩ := hm
  obtain ⟨s, hs_mem, hmid_s⟩ := SFRegex.mem_unionList_lang.mp hside_u
  obtain ⟨rM, rR, rN, rfl, hrM, hrR, hrN⟩ := hsides s hs_mem
  simp only [compSide, SFRegex.lang, mem_langConcat, Set.mem_singleton_iff] at hmid_s
  obtain ⟨aM, _, haM, ⟨bM, _, hbM, ⟨_, _, rfl, ⟨aR, _, haR, ⟨bR, _, hbR, ⟨_, _, rfl,
    ⟨vR0, _, hvR0, ⟨_, _, rfl, ⟨uL1, _, huL1, ⟨_, _, rfl, ⟨aN, bN, haN, hbN, rfl⟩,
      rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hmid_eq2⟩ := hmid_s
  let rowA := uL0 ++ [.mark ⟨k' + 1, hk⟩] ++ aL ++ bL ++ [.mark ⟨k' + 1, hk⟩] ++ aM ++ bM ++
    [.mark ⟨k' + 1, hk⟩] ++ aR ++ bR ++ [.mark ⟨k' + 1, hk⟩] ++ vR0
  let rowB := uL1 ++ [.mark ⟨k' + 1, hk⟩] ++ aN ++ bN ++ [.mark ⟨k' + 1, hk⟩] ++ vR1
  have hrowA_no : SM73Alpha.mark ⟨k' + 2, hk1⟩ ∉ rowA :=
    mem_noMarkGe_top.mp (noMarkGe_append (noMarkGe_append (noMarkGe_append (noMarkGe_append
      (noMarkGe_append (noMarkGe_append (noMarkGe_append (noMarkGe_append (noMarkGe_append
        (noMarkGe_append (noMarkGe_append huL0 (mark_lt_mem_noMarkGe hk (by omega)))
          (noMarkGe_mono (Nat.le_succ _) haL))
          (bits_mem_noMarkGe (hrL _ hbL).2)) (mark_lt_mem_noMarkGe hk (by omega)))
          (noMarkGe_mono (Nat.le_succ _) haM))
          (bits_mem_noMarkGe (hrM _ hbM).2)) (mark_lt_mem_noMarkGe hk (by omega)))
          (noMarkGe_mono (Nat.le_succ _) haR))
          (bits_mem_noMarkGe (hrR _ hbR).2)) (mark_lt_mem_noMarkGe hk (by omega))) hvR0)
  have hrowB_no : SM73Alpha.mark ⟨k' + 2, hk1⟩ ∉ rowB :=
    mem_noMarkGe_top.mp (noMarkGe_append (noMarkGe_append (noMarkGe_append (noMarkGe_append
      (noMarkGe_append huL1 (mark_lt_mem_noMarkGe hk (by omega))) (noMarkGe_mono (Nat.le_succ _) haN))
        (bits_mem_noMarkGe (hrN _ hbN).2)) (mark_lt_mem_noMarkGe hk (by omega))) hvR1)
  obtain ⟨preR, postR, hrows_eq, _, _⟩ := delim_split_adj_subblocks (SM73Alpha.mark ⟨k' + 2, hk1⟩) hrows_no
    hrowA_no hrowB_no (show u ++ [.mark ⟨k' + 2, hk1⟩] ++ rowA ++ [.mark ⟨k' + 2, hk1⟩] ++ rowB ++
      [.mark ⟨k' + 2, hk1⟩] ++ v = [.mark ⟨k' + 2, hk1⟩] ++ rows.flatMap (· ++ [.mark ⟨k' + 2, hk1⟩]) by
        rw [← hmid_eq2] at heq; simpa [compTrace, rows, rowFn, rowA, rowB, K, m, S, List.append_assoc] using heq)
  have ht_lt : preR.length + 1 < T + 1 := by
    have := congrArg List.length hrows_eq; simp [rows] at this; omega
  have hgetA : rows[preR.length]? = some rowA := by
    rw [hrows_eq, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  have hgetB : rows[preR.length + 1]? = some rowB := by
    rw [hrows_eq, List.append_assoc, List.getElem?_append_right (Nat.le_succ _),
      show preR.length + 1 - preR.length = 1 by omega]; rfl
  have hrowA_eq : rowA = rowFn preR.length := range_map_getElem?_eq rowFn (by omega) hgetA
  have hrowB_eq : rowB = rowFn (preR.length + 1) := range_map_getElem?_eq rowFn ht_lt hgetB
  let mkB (t : ℕ) : List (List (SM73Alpha K)) := (List.finRange S).map fun j =>
    frame K m k' hk' (fun p => pairBits (addrBits (tower k' m) j.val p.val)) ++
      cellToBits M K (configCell (M.runConfig x S hS t) j)
  have hmkB_no : ∀ t b, b ∈ mkB t → SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ b := fun t b hb => by
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    exact noMark_not_mark_self hk (frame_mem_noMarkGe_succ hk' fun p c hc => (pairBits_valid K _).2 c hc)
      (cellToBits_bits M K _)
  have hmkB_fr : ∀ t, rowFn t = [.mark ⟨k' + 1, hk⟩] ++ (mkB t).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) :=
    fun t => by simp only [rowFn, frame, mkB, List.flatMap_map]; rfl
  obtain ⟨jA, hjA, hgetL, hgetM, hgetR⟩ := delim_match_three (SM73Alpha.mark ⟨k' + 1, hk⟩)
    (hmkB_no preR.length) (noMark_not_mark_self hk haL (hrL _ hbL).2) (noMark_not_mark_self hk haM (hrM _ hbM).2)
    (noMark_not_mark_self hk haR (hrR _ hbR).2)
    (show uL0 ++ [.mark ⟨k' + 1, hk⟩] ++ (aL ++ bL) ++ [.mark ⟨k' + 1, hk⟩] ++ (aM ++ bM) ++
      [.mark ⟨k' + 1, hk⟩] ++ (aR ++ bR) ++ [.mark ⟨k' + 1, hk⟩] ++ vR0 =
      [.mark ⟨k' + 1, hk⟩] ++ (mkB preR.length).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) by
        rw [← hmkB_fr, ← hrowA_eq]; simp [rowA, List.append_assoc])
  have hjA_S : jA + 2 < S := by simpa [mkB] using hjA
  let iM : Fin S := ⟨jA + 1, by omega⟩
  have hM_eq := frame_succ_block_eq (q := iM) (hrM _ hbM).1 hgetM
  have hL_eq := frame_succ_block_eq (q := ⟨jA, by omega⟩) (hrL _ hbL).1 hgetL
  have hR_eq := frame_succ_block_eq (q := ⟨jA + 2, hjA_S⟩) (hrR _ hbR).1 hgetR
  obtain ⟨preB, _, hB_eq, _, _⟩ := delim_split_subblock (SM73Alpha.mark ⟨k' + 1, hk⟩)
    (hmkB_no (preR.length + 1)) (noMark_not_mark_self hk haN (hrN _ hbN).2)
    (show uL1 ++ [.mark ⟨k' + 1, hk⟩] ++ (aN ++ bN) ++ [.mark ⟨k' + 1, hk⟩] ++ vR1 =
      [.mark ⟨k' + 1, hk⟩] ++ (mkB (preR.length + 1)).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) by
        rw [← hmkB_fr, ← hrowB_eq]; simp [rowB, List.append_assoc])
  have hpreB_lt : preB.length < S := by have := congrArg List.length hB_eq; simp [mkB] at this; omega
  let iN : Fin S := ⟨preB.length, hpreB_lt⟩
  have hgetN : (mkB (preR.length + 1))[iN.val]? = some (aN ++ bN) := by
    dsimp [iN]; rw [hB_eq, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
  have hN_eq := frame_succ_block_eq (q := iN) (hrN _ hbN).1 hgetN
  have hbt_len : bTail.length = wCell M := ((bitsLen_lang K (wCell M) bTail).mp hbTail).1
  let mid_sep := bM ++ [.mark ⟨k' + 1, hk⟩] ++ aR ++ bR ++ [.mark ⟨k' + 1, hk⟩] ++
    vR0 ++ [.mark ⟨k' + 2, hk1⟩] ++ uL1 ++ [.mark ⟨k' + 1, hk⟩]
  have hsmW_eq : smW = aM ++ mid_sep ++ aN := by
    have hcomb : smW ++ bTail = (aM ++ mid_sep ++ aN) ++ bN := by
      rw [hmid_eq1, ← hmid_eq2]; simp [mid_sep, List.append_assoc]
    exact (leaf_from_block_suffix_gen hbt_len (hrN _ hbN).1 hcomb).2
  have hgood : GoodMidSep K (k' + 1) mid_sep :=
    ⟨bM, ⟨k' + 1, hk⟩, ⟨k' + 1, hk⟩,
      aR ++ bR ++ [.mark ⟨k' + 1, hk⟩] ++ vR0 ++ [.mark ⟨k' + 2, hk1⟩] ++ uL1 ++ [.mark ⟨k' + 1, hk⟩],
      (hrM _ hbM).2, le_refl _, le_refl _, (by simp [mid_sep, List.append_assoc]),
      (by simpa [mid_sep, List.append_assoc] using getLast?_append_singleton
            (bM ++ [SM73Alpha.mark ⟨k' + 1, hk⟩] ++ aR ++ bR ++ [SM73Alpha.mark ⟨k' + 1, hk⟩] ++ vR0 ++
              [SM73Alpha.mark ⟨k' + 2, hk1⟩] ++ uL1) (SM73Alpha.mark ⟨k' + 1, hk⟩))⟩
  rw [hsmW_eq, hM_eq.1, hN_eq.1] at hsmW
  have hfr_eq := (Same_lang_iff hk' hm1 (fun p => pairBits_valid K _) (fun p => pairBits_valid K _) hgood).mp hsmW
  have hi_eq : iM = iN := addrFrame_injective hk' (congrArg (frame K m k' hk') hfr_eq)
  refine ⟨preR.length, (by omega), iM, (by dsimp [iM]; omega), hjA_S, rM, rR, rN, hs_mem, ?_, ?_, ?_, ?_⟩
  · have hiML : (⟨iM.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) iM.isLt⟩ : Fin S) = ⟨jA, by omega⟩ := Fin.ext rfl
    rw [hiML]; exact hL_eq.2 ▸ hbL
  · exact hM_eq.2 ▸ hbM
  · have hiMR : (⟨iM.val + 1, hjA_S⟩ : Fin S) = ⟨jA + 2, hjA_S⟩ := Fin.ext rfl; rw [hiMR]; exact hR_eq.2 ▸ hbR
  · have hbN' : cellToBits M (k' + 3) (configCell (M.runConfig x S hS (preR.length + 1)) iN) ∈ rN.lang :=
      hN_eq.2 ▸ hbN
    exact Eq.ndrec
      (motive := fun j => cellToBits M (k' + 3) (configCell (M.runConfig x S hS (preR.length + 1)) j) ∈ rN.lang)
      hbN' hi_eq.symm
private theorem compTrace_not_mem_compDefectClauses (M : SM73TM) (x : List Bool) (k' T : ℕ)
    (hacc : (M.runConfig x (tower (k' + 1) (max 1 x.length))
      (tower_pos (Nat.le_max_left 1 x.length)) T).state = M.qAccept) :
    compTrace M x k' T ∉ (nonAcceptingCompRegexWith M x k').lang := by
  let K := k' + 3; let m := max 1 x.length; let S := tower (k' + 1) m
  have hm1 : 1 ≤ m := Nat.le_max_left 1 x.length; have hS : 0 < S := tower_pos hm1
  have hS2 : 2 ≤ S := by simpa [S, tower_succ] using Nat.pow_le_pow_right (by decide : 0 < 2) (tower_pos (k := k')
    hm1)
  have hk' : k' < K := (by omega); have hk : k' + 1 < K := (by omega); have hk1 : k' + 2 < K := (by omega)
  let rowFn (t : ℕ) : List (SM73Alpha K) :=
    frame K m (k' + 1) hk fun i => cellToBits M K (configCell (M.runConfig x S hS t) i)
  let rows := (List.range (T + 1)).map rowFn
  have hrows_no : ∀ r ∈ rows, SM73Alpha.mark ⟨k' + 2, hk1⟩ ∉ r := fun r hr => by
    rcases List.mem_map.mp hr with ⟨t, _, rfl⟩
    exact mem_noMarkGe_top.mp (frame_mem_noMarkGe_succ hk fun i => cellToBits_bits M K _)
  have htr_eq : compTrace M x k' T = [.mark ⟨k' + 2, hk1⟩] ++ rows.flatMap (· ++ [.mark ⟨k' + 2, hk1⟩]) := rfl
  have hcell_lb : ∀ c b, b ∈ (cellRegex M K c).lang → b.length = wCell M ∧ ∀ a ∈ b, a = .b0 ∨ a = .b1 :=
    fun c b hb => by rw [cellRegex, SFRegex.exactWord_lang, Set.mem_singleton_iff] at hb; subst hb
                     exact ⟨cellToBits_length M K c, cellToBits_bits M K c⟩
  have hnc_lb : ∀ c b, b ∈ (notCellRegex M K c).lang → b.length = wCell M ∧ ∀ a ∈ b, a = .b0 ∨ a = .b1 :=
    fun c b hb => let h := (notCellRegex_lang M K c b).mp hb; ⟨h.1, h.2.1⟩
  have hbl_lb : ∀ b, b ∈ (bitsLen K (wCell M)).lang → b.length = wCell M ∧ ∀ a ∈ b, a = .b0 ∨ a = .b1 :=
    fun b hb => (bitsLen_lang K (wCell M) b).mp hb
  have hnh_lb : ∀ b, b ∈ (noHeadRegex M K).lang → b.length = wCell M ∧ ∀ a ∈ b, a = .b0 ∨ a = .b1 :=
    fun b hb => noHeadRegex_len_bits hb
  have hcell_eq : ∀ c₁ c₂, cellToBits M K c₁ ∈ (cellRegex M K c₂).lang → c₁ = c₂ := fun c₁ c₂ h => by
    rw [cellRegex, SFRegex.exactWord_lang, Set.mem_singleton_iff] at h; exact cellToBits_injective h
  have hnc_ne : ∀ c₁ c₂, cellToBits M K c₁ ∈ (notCellRegex M K c₂).lang → c₁ ≠ c₂ := fun c₁ c₂ h hEq =>
    ((notCellRegex_lang M K c₂ _).mp h).2.2 (congrArg (cellToBits M K) hEq)
  intro hw; rw [nonAcceptingCompRegexWith, SFRegex.mem_unionList_lang] at hw
  obtain ⟨e, he, hmem⟩ := hw; dsimp only [compDefectClauses] at he
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with ((rfl | rfl | rfl | rfl) | hinit) | hstep
  · simp only [SFRegex.lang, Set.mem_compl_iff, mem_langConcat, Set.mem_singleton_iff,
      SFRegex.sigmaStar_lang, Set.mem_univ] at hmem
    apply hmem
    have hrow0 : rows = rowFn 0 :: (List.range (T + 1)).tail.map rowFn := by
      simp [rows, List.range_succ_eq_map]
    obtain ⟨uTail, huTail, _⟩ := delim_cons_flatMap_eq_append (SM73Alpha.mark ⟨k' + 2, hk1⟩)
      ((List.range (T + 1)).tail.map rowFn)
    refine ⟨[.mark ⟨k' + 2, hk1⟩], (rowFn 0 ++ uTail) ++ [.mark ⟨k' + 2, hk1⟩], rfl,
      ⟨rowFn 0 ++ uTail, [.mark ⟨k' + 2, hk1⟩], trivial, rfl, rfl⟩, ?_⟩
    rw [htr_eq, hrow0, List.flatMap_cons]
    have htail_eq : [SM73Alpha.mark ⟨k' + 2, hk1⟩] ++ rowFn 0 ++
        ([SM73Alpha.mark ⟨k' + 2, hk1⟩] ++
          ((List.range (T + 1)).tail.map rowFn).flatMap (· ++ [.mark ⟨k' + 2, hk1⟩])) =
        [SM73Alpha.mark ⟨k' + 2, hk1⟩] ++ rowFn 0 ++ (uTail ++ [.mark ⟨k' + 2, hk1⟩]) :=
      congrArg ([SM73Alpha.mark ⟨k' + 2, hk1⟩] ++ rowFn 0 ++ ·) huTail
    simpa [List.append_assoc] using htail_eq.symm
  · simp only [SFRegex.lang, Set.mem_singleton_iff] at hmem; have hlen := congrArg List.length hmem
    have hrow0 : rows = rowFn 0 :: (List.range (T + 1)).tail.map rowFn := by
      simp [rows, List.range_succ_eq_map]
    rw [htr_eq, hrow0, List.flatMap_cons] at hlen; simp at hlen
  · simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ,
      Set.mem_singleton_iff, SFRegex.sfInter_lang, Set.mem_inter_iff] at hmem
    obtain ⟨u, _, _, ⟨_, _, rfl, ⟨r, _, ⟨hr_no, hr_bad⟩, ⟨_, v, rfl, _, rfl⟩, rfl⟩, rfl⟩, heq⟩ := hmem
    obtain ⟨pre, post, hreq, _, _⟩ := delim_split_subblock (SM73Alpha.mark ⟨k' + 2, hk1⟩) hrows_no
      (mem_noMarkGe_top.mp hr_no) (by rw [← htr_eq]; simpa [List.append_assoc] using heq)
    have hr_in : r ∈ rows := by rw [hreq]; simp
    rcases List.mem_map.mp hr_in with ⟨t, _, rfl⟩
    exact ((badFrameRegex_lang_iff hk hm1 (badCellRegex M K) (rowFn t)).mpr
      ⟨_, fun i => ⟨cellToBits_length M K _, cellToBits_bits M K _,
        (not_mem_badCellRegex_iff M K _).mpr ⟨_, rfl⟩⟩, rfl⟩) hr_bad
  · dsimp only [compLastRowClause] at hmem
    simp only [SFRegex.lang, mem_langConcat, SFRegex.sigmaStar_lang, Set.mem_univ, Set.mem_singleton_iff,
      SFRegex.sfInter_lang, Set.mem_inter_iff, Set.mem_compl_iff] at hmem
    obtain ⟨u, _, _, ⟨_, _, rfl, ⟨r, _, ⟨hr_no, hr_noAcc⟩, rfl, rfl⟩, rfl⟩, heq⟩ := hmem
    obtain ⟨pre, post, hreq, _, hpost⟩ := delim_split_subblock (SM73Alpha.mark ⟨k' + 2, hk1⟩) hrows_no
      (mem_noMarkGe_top.mp hr_no) (by rw [← htr_eq]; simpa [List.append_assoc] using heq)
    have hpost0 : post = [] := by
      cases post with
      | nil => rfl
      | cons b bs => have hlen := congrArg List.length hpost; simp [List.flatMap_cons] at hlen
    subst hpost0
    have hlen_pre : pre.length = T := by have := congrArg List.length hreq; simp [rows] at this; omega
    have hgetT : rows[T]? = some r := by
      rw [hreq, ← hlen_pre, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self]; rfl
    have hr_eq : r = rowFn T := range_map_getElem?_eq rowFn (Nat.lt_succ_self T) hgetT; apply hr_noAcc; rw [hr_eq]
    let C := M.runConfig x S hS T; let iH := C.head
    have hiLt : iH.val < S := iH.isLt; have hCs : C.state = M.qAccept := hacc
    let bs := (List.finRange S).map fun j =>
      frame K m k' hk' (fun p => pairBits (addrBits (tower k' m) j.val p.val)) ++ cellToBits M K (configCell C j)
    have hsp : bs = bs.take iH.val ++ [frame K m k' hk' (fun p => pairBits (addrBits (tower k' m) iH.val p.val)) ++
        cellToBits M K (some M.qAccept, C.tape iH)] ++ bs.drop (iH.val + 1) := by
      have h1 := List.take_append_drop iH.val bs
      have hd : bs.drop iH.val = (frame K m k' hk' (fun p => pairBits (addrBits (tower k' m) iH.val p.val)) ++
          cellToBits M K (some M.qAccept, C.tape iH)) :: bs.drop (iH.val + 1) := by
        rw [← List.getElem_cons_drop (by simp [bs])]; simp only [bs, List.getElem_map, List.getElem_finRange]
        have heq_iH : ∀ (h1 : (List.finRange S).length = S) (h2 : iH.val < (List.finRange S).length),
            Fin.cast h1 ⟨iH.val, h2⟩ = iH := fun _ _ => Fin.ext (by simp)
        rw [heq_iH]; simp [configCell, iH, hCs]
      rw [hd] at h1; simpa [List.append_assoc] using h1.symm
    refine ⟨[.mark ⟨k' + 1, hk⟩] ++ (bs.take iH.val).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ++
        frame K m k' hk' (fun p => pairBits (addrBits (tower k' m) iH.val p.val)), _, trivial,
      ⟨cellToBits M K (some M.qAccept, C.tape iH), _,
        (SFRegex.mem_unionList_lang ..).mpr ⟨_, List.mem_map.mpr ⟨C.tape iH, (C.tape iH).mem_all, rfl⟩,
          by dsimp only [K]; simp [cellRegex, SFRegex.exactWord_lang]⟩,
        ⟨[.mark ⟨k' + 1, hk⟩], (bs.drop (iH.val + 1)).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]),
          rfl, trivial, rfl⟩, rfl⟩, ?_⟩
    have hfr : rowFn T = [.mark ⟨k' + 1, hk⟩] ++ bs.flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) := by
      simp only [rowFn, frame, bs, C, List.flatMap_map]; rfl
    rw [hfr]; conv_rhs => rw [hsp, List.flatMap_append, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil]
    simp [List.append_assoc]
  · dsimp only [compInitClauses] at hinit
    let bs0 := (List.finRange S).map fun j =>
      frame K m k' hk' (fun p => pairBits (addrBits (tower k' m) j.val p.val)) ++
        cellToBits M K (configCell (M.initConfig x S hS) j)
    have hbs0_no : ∀ b ∈ bs0, SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ b := fun b hb => by
      rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
      exact noMark_not_mark_self hk (frame_mem_noMarkGe_succ hk' fun p c hc => (pairBits_valid K _).2 c hc)
        (cellToBits_bits M K _)
    have hrow0_hd : rows = rowFn 0 :: (List.range (T + 1)).tail.map rowFn := by
      simp [rows, List.range_succ_eq_map]
    have hrow0_fr : rowFn 0 = [.mark ⟨k' + 1, hk⟩] ++ bs0.flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) := by
      simp only [rowFn, frame, bs0, SM73TM.runConfig, List.flatMap_map]; rfl
    rcases List.mem_cons.mp hinit with rfl | hpc
    · simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff, SFRegex.sigmaStar_lang, Set.mem_univ] at hmem
      obtain ⟨_, _, rfl, ⟨_, _, rfl, ⟨pm, _, hpm, ⟨midN, _, hmidN, ⟨b, _, hb, ⟨_, _, rfl,
        ⟨aft, _, haft, ⟨_, v, rfl, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, heq⟩ := hmem
      obtain ⟨xs, hxs_len, hxs_no, rfl⟩ := (blkKPow_lang hk m pm).mp hpm
      let r0 := [.mark ⟨k' + 1, hk⟩] ++ xs.flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ++ midN ++ b ++
        [.mark ⟨k' + 1, hk⟩] ++ aft
      have hr0_no : SM73Alpha.mark ⟨k' + 2, hk1⟩ ∉ r0 :=
        mem_noMarkGe_top.mp (noMarkGe_append (noMarkGe_append (noMarkGe_append
          (noMarkGe_append (noMarkGe_append (mark_lt_mem_noMarkGe hk (by omega))
            (flatMap_mem_noMarkGe_succ hk hxs_no)) hmidN)
            (bits_mem_noMarkGe (hnc_lb _ _ hb).2)) (mark_lt_mem_noMarkGe hk (by omega))) haft)
      have hheq' : r0 ++ [.mark ⟨k' + 2, hk1⟩] ++ v = rowFn 0 ++ [.mark ⟨k' + 2, hk1⟩] ++
          ((List.range (T + 1)).tail.map rowFn).flatMap (· ++ [.mark ⟨k' + 2, hk1⟩]) := by
        rw [htr_eq, hrow0_hd, List.flatMap_cons] at heq
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
        simpa [r0, List.append_assoc] using heq
      have hr0_eq := (delim_prefix_unique (SM73Alpha.mark ⟨k' + 2, hk1⟩) hr0_no
        (hrows_no (rowFn 0) (by rw [hrow0_hd]; exact List.mem_cons_self))
        (by simpa [List.append_assoc] using hheq')).1
      have htake_eq : xs = bs0.take m ∧ midN ++ b ++ [.mark ⟨k' + 1, hk⟩] ++ aft =
          (bs0.drop m).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) := by
        have h1 : xs.flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ++ (midN ++ b ++ [.mark ⟨k' + 1, hk⟩] ++ aft) =
            (bs0.take m).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ++ (bs0.drop m).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) := by
          rw [← List.flatMap_append, List.take_append_drop]; have h2 := hr0_eq; rw [hrow0_fr] at h2
          simp only [r0, List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at h2
          simpa [List.append_assoc] using h2
        have hlen_t : (bs0.take m).length = m := List.length_take_of_le
          (by simp [bs0]; exact tower_mono_left (Nat.zero_le (k' + 1)) m)
        exact delim_flatMap_prefix_eq (SM73Alpha.mark ⟨k' + 1, hk⟩)
          (fun a ha => (noMarkGe_lang K (k' + 1) a).mp (hxs_no a ha) ⟨k' + 1, hk⟩ (le_refl _))
          (fun a ha => hbs0_no a (List.mem_of_mem_take ha)) (hxs_len.trans hlen_t.symm) h1
      have hb_no : SM73Alpha.mark ⟨k' + 1, hk⟩ ∉ b := fun h => by
        rcases (hnc_lb _ _ hb).2 _ h with h1 | h1 <;> cases h1
      obtain ⟨preB, _, _, pB, hbsB_eq, hblkB, _, _⟩ := delim_block_suffix_at (SM73Alpha.mark ⟨k' + 1, hk⟩)
        (fun a ha => hbs0_no a (List.mem_of_mem_drop ha)) hb_no
        (by intro h0; have := congrArg List.length h0; rw [(hnc_lb _ _ hb).1] at this; simp [wCell, stateWidth] at this)
        (show ([.mark ⟨k' + 1, hk⟩] ++ midN) ++ b ++ [.mark ⟨k' + 1, hk⟩] ++ aft =
          [.mark ⟨k' + 1, hk⟩] ++ (bs0.drop m).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) by
            rw [← htake_eq.2]; simp [List.append_assoc])
      have hidx_lt : m + preB.length < S := by
        have hl := congrArg List.length hbsB_eq; simp [bs0] at hl; omega
      let qB : Fin S := ⟨m + preB.length, hidx_lt⟩
      have hgetB : bs0[qB.val]? = some (pB ++ b) := by
        have h1 : (bs0.drop m)[preB.length]? = some (pB ++ b) := by
          rw [hbsB_eq, List.append_assoc, List.getElem?_append_right (le_refl _), Nat.sub_self, hblkB]; rfl
        simpa [qB, List.getElem?_drop] using h1
      have hb_eq := (frame_succ_block_eq (q := qB) (hnc_lb _ _ hb).1 hgetB).2
      have hbl_eq : configCell (M.initConfig x S hS) qB = (none, .blank) := by
        rw [configCell_initConfig]
        have : x.length ≤ qB.val := by have := Nat.le_max_right 1 x.length; dsimp [qB]; omega
        simp [initCellAt, show qB.val ≠ 0 by dsimp [qB]; omega, List.getElem?_eq_none this]
      exact hnc_ne _ _ (hb_eq ▸ hb) hbl_eq
    · rcases List.mem_map.mp hpc with ⟨i, _, rfl⟩
      simp only [SFRegex.lang, mem_langConcat, Set.mem_singleton_iff, SFRegex.sigmaStar_lang, Set.mem_univ] at hmem
      obtain ⟨_, _, rfl, ⟨_, _, rfl, ⟨pi, _, hpi, ⟨a, _, ha, ⟨b, _, hb, ⟨_, v, rfl, _, rfl⟩, rfl⟩, rfl⟩,
        rfl⟩, rfl⟩, heq⟩ := hmem
      obtain ⟨xs, hxs_len, hxs_no, rfl⟩ := (blkKPow_lang hk i.val pi).mp hpi
      have hi_lt : i.val < S := lt_of_lt_of_le i.isLt (tower_mono_left (Nat.zero_le (k' + 1)) m)
      have h1 : xs.flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ++ ((a ++ b) ++ [.mark ⟨k' + 1, hk⟩] ++ v) =
          (bs0.take i.val).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ++
            ((bs0.drop i.val).flatMap (· ++ [.mark ⟨k' + 1, hk⟩]) ++ [.mark ⟨k' + 2, hk1⟩] ++
              ((List.range (T + 1)).tail.map rowFn).flatMap (· ++ [.mark ⟨k' + 2, hk1⟩])) := by
        rw [htr_eq, hrow0_hd, List.flatMap_cons, hrow0_fr, ← List.take_append_drop i.val bs0,
          List.flatMap_append] at heq
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.cons.injEq, true_and] at heq
        simpa [List.append_assoc] using heq
      have hlen_t : (bs0.take i.val).length = i.val := List.length_take_of_le (by simp [bs0]; omega)
      have hrem := (delim_flatMap_prefix_eq (SM73Alpha.mark ⟨k' + 1, hk⟩)
        (fun c hc => (noMarkGe_lang K (k' + 1) c).mp (hxs_no c hc) ⟨k' + 1, hk⟩ (le_refl _))
        (fun c hc => hbs0_no c (List.mem_of_mem_take hc)) (hxs_len.trans hlen_t.symm) h1).2
      have hdrop : bs0.drop i.val = bs0[i.val]'(by simp [bs0, hi_lt]) :: bs0.drop (i.val + 1) :=
        (List.getElem_cons_drop (by simp [bs0, hi_lt])).symm
      rw [hdrop, List.flatMap_cons] at hrem
      have hab_eq := (delim_prefix_unique (SM73Alpha.mark ⟨k' + 1, hk⟩) (noMark_not_mark_self hk ha (hnc_lb _ _ hb).2)
        (hbs0_no _ (List.getElem_mem _)) (by simpa [List.append_assoc] using hrem)).1
      have hgetI : bs0[i.val]? = some (a ++ b) := by
        rw [List.getElem?_eq_getElem (by simp [bs0, hi_lt]), ← hab_eq]
      have hb_eq := (frame_succ_block_eq (q := ⟨i.val, hi_lt⟩) (hnc_lb _ _ hb).1 hgetI).2
      exact hnc_ne _ _ (hb_eq ▸ hb) (configCell_initConfig M x S hS ⟨i.val, hi_lt⟩)
  · dsimp only [compStepSuccClauses] at hstep
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hstep
    rcases hstep with ((((hL0 | hL1) | hL2) | ((hR0 | hR1) | hR2)) | (rfl | rfl | rfl)) | hI2
    · rcases List.mem_map.mp hL0 with ⟨g, _, rfl⟩
      obtain ⟨t, _, h0, h1, hN⟩ := compLeftWrap_match M x k' T hS2 (hcell_lb _) hnh_lb (hnc_lb _) hmem
      obtain ⟨hne0, hg⟩ := configCell_eq_none (hcell_eq _ _ h0)
      have hne1 := noHead_configCell ((noHeadRegex_cell_iff M K _).mp h1); dsimp only [S, m] at hS2 hS ⊢
      have hhc := configCell_stepConfig_cases M (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t) ⟨0, hS⟩
      exact hnc_ne _ _ hN (by
        change configCell (M.stepConfig (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t)) ⟨0, hS⟩ = _
        rw [hhc.2.2.2 hne0 (by dsimp; omega) (fun _ he => hne1 (Fin.ext (by dsimp at he ⊢; omega))), hg])
    · rcases List.mem_flatMap.mp hL1 with ⟨q, _, hq⟩; rcases List.mem_map.mp hq with ⟨g, _, rfl⟩
      obtain ⟨t, _, h0, _, hN⟩ := compLeftWrap_match M x k' T hS2 (hcell_lb _) hbl_lb (hnc_lb _) hmem
      obtain ⟨hhi, hqs, hge⟩ := configCell_eq_some (hcell_eq _ _ h0); dsimp only [S, m] at hS2 hS ⊢
      have hhc := configCell_stepConfig_cases M (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t) ⟨0, hS⟩
      have h1 : decide ((0 : ℕ) = 0) = true := rfl
      have h2 : decide ((0 : ℕ) + 1 = tower (k' + 1) (max 1 x.length)) = false := decide_eq_false (by omega)
      exact hnc_ne _ _ hN (by
        change configCell (M.stepConfig (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t)) ⟨0, hS⟩ = _
        rw [hhc.1 hhi, h1, h2, hqs, hge])
    · rcases List.mem_flatMap.mp hL2 with ⟨qR, _, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨gR, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨g, _, rfl⟩
      obtain ⟨t, _, h0, hr1, hN⟩ := compLeftWrap_match M x k' T hS2 (hcell_lb _) (hcell_lb _) (hnc_lb _) hmem
      obtain ⟨_, hg⟩ := configCell_eq_none (hcell_eq _ _ h0)
      obtain ⟨hR, hqR, hgR⟩ := configCell_eq_some (hcell_eq _ _ hr1); dsimp only [S, m] at hS2 hS ⊢
      have hhc := configCell_stepConfig_cases M (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t) ⟨0, hS⟩
      exact hnc_ne _ _ hN (by
        change configCell (M.stepConfig (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t)) ⟨0, hS⟩ = _
        rw [hhc.2.2.1 (Nat.lt_of_lt_of_le (by decide : 0 + 1 < 2) hS2) hR, hR, hqR, hgR, hg])
    · rcases List.mem_map.mp hR0 with ⟨g, _, rfl⟩
      obtain ⟨t, _, hL, hM, hN⟩ := compRightWrap_match M x k' T hS2 hnh_lb (hcell_lb _) (hnc_lb _) hmem
      obtain ⟨hneM, hg⟩ := configCell_eq_none (hcell_eq _ _ hM)
      have hneL := noHead_configCell ((noHeadRegex_cell_iff M K _).mp hL)
      dsimp only [S, m] at hS2 hS ⊢; have hhc := configCell_stepConfig_cases M (M.runConfig x (tower (k' + 1) (max 1
        x.length)) hS t) ⟨tower (k' + 1) (max 1 x.length) - 1, by omega⟩
      exact hnc_ne _ _ hN (by
        change configCell (M.stepConfig (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t)) ⟨tower (k' + 1) (max 1
          x.length) - 1, by omega⟩ = _
        rw [hhc.2.2.2 hneM (fun _ he => hneL (Fin.ext (by dsimp at he ⊢; omega))) (by dsimp; omega), hg])
    · rcases List.mem_flatMap.mp hR1 with ⟨q, _, hq⟩; rcases List.mem_map.mp hq with ⟨g, _, rfl⟩
      obtain ⟨t, _, _, hM, hN⟩ := compRightWrap_match M x k' T hS2 hbl_lb (hcell_lb _) (hnc_lb _) hmem
      obtain ⟨hhi, hqs, hge⟩ := configCell_eq_some (hcell_eq _ _ hM)
      dsimp only [S, m] at hS2 hS ⊢; have hhc := configCell_stepConfig_cases M (M.runConfig x (tower (k' + 1) (max 1
        x.length)) hS t) ⟨tower (k' + 1) (max 1 x.length) - 1, by omega⟩
      have h1 : decide (tower (k' + 1) (max 1 x.length) - 1 = 0) = false := decide_eq_false (by omega)
      have h2 : decide (tower (k' + 1) (max 1 x.length) - 1 + 1 = tower (k' + 1) (max 1 x.length)) = true :=
        decide_eq_true (by omega)
      exact hnc_ne _ _ hN (by
        change configCell (M.stepConfig (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t)) ⟨tower (k' + 1) (max 1
          x.length) - 1, by omega⟩ = _
        rw [hhc.1 hhi, h1, h2, hqs, hge])
    · rcases List.mem_flatMap.mp hR2 with ⟨qL, _, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨gL, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨g, _, rfl⟩
      obtain ⟨t, _, hL, hM, hN⟩ := compRightWrap_match M x k' T hS2 (hcell_lb _) (hcell_lb _) (hnc_lb _) hmem
      obtain ⟨hhiL, hqL, hgL⟩ := configCell_eq_some (hcell_eq _ _ hL)
      obtain ⟨_, hg⟩ := configCell_eq_none (hcell_eq _ _ hM)
      dsimp only [S, m] at hS2 hS ⊢; have hhc := configCell_stepConfig_cases M (M.runConfig x (tower (k' + 1) (max 1
        x.length)) hS t) ⟨tower (k' + 1) (max 1 x.length) - 1, by omega⟩
      have hhiL' : (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t).head = ⟨(tower (k' + 1) (max 1 x.length) -
        1) - 1, by omega⟩ := by
        simpa only [show tower (k' + 1) (max 1 x.length) - 1 - 1 = tower (k' + 1) (max 1 x.length) - 2 by omega] using
          hhiL
      exact hnc_ne _ _ hN (by
        change configCell (M.stepConfig (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t)) ⟨tower (k' + 1) (max 1
          x.length) - 1, by omega⟩ = _
        rw [hhc.2.1 (Nat.sub_pos_of_lt hS2) hhiL', hhiL, hqL, hgL, hg])
    · obtain ⟨t, _, i, hi0, hiS, _, _, _, hsd, hL, hM, hR, hN⟩ :=
        compIntWrap_match M x k' T hnh_lb (fun s hs => by
          rcases List.mem_map.mp hs with ⟨g, _, rfl⟩; exact ⟨_, _, _, rfl, hcell_lb _, hnh_lb, hnc_lb _⟩) hmem
      rcases List.mem_map.mp hsd with ⟨g, _, heq⟩
      have hinj : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : SFRegex (SM73Alpha K)},
          compSide k' a₁ b₁ c₁ = compSide k' a₂ b₂ c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := fun h => by
        simp only [compSide, SFRegex.concat.injEq, true_and] at h; exact ⟨h.1, h.2.1, h.2.2⟩
      obtain ⟨rfl, rfl, rfl⟩ := hinj heq.symm; obtain ⟨hneM, hg⟩ := configCell_eq_none (hcell_eq _ _ hM)
      have hneL := noHead_configCell ((noHeadRegex_cell_iff M K _).mp hL)
      have hneR := noHead_configCell ((noHeadRegex_cell_iff M K _).mp hR); dsimp only [S, m] at hS2 hS ⊢
      have hhc := configCell_stepConfig_cases M (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t) i
      exact hnc_ne _ _ hN (by
        change configCell (M.stepConfig (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t)) i = _
        rw [hhc.2.2.2 hneM (fun _ he => hneL (Fin.ext he)) (fun _ he => hneR (Fin.ext he)), hg])
    · obtain ⟨t, _, i, hi0, hiS, _, _, _, hsd, _, hM, _, hN⟩ :=
        compIntWrap_match M x k' T hbl_lb (fun s hs => by
          rcases List.mem_flatMap.mp hs with ⟨q, _, hq⟩; rcases List.mem_map.mp hq with ⟨g, _, rfl⟩
          exact ⟨_, _, _, rfl, hcell_lb _, hbl_lb, hnc_lb _⟩) hmem
      rcases List.mem_flatMap.mp hsd with ⟨q, _, hq⟩; rcases List.mem_map.mp hq with ⟨g, _, heq⟩
      have hinj : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : SFRegex (SM73Alpha K)},
          compSide k' a₁ b₁ c₁ = compSide k' a₂ b₂ c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := fun h => by
        simp only [compSide, SFRegex.concat.injEq, true_and] at h; exact ⟨h.1, h.2.1, h.2.2⟩
      obtain ⟨rfl, rfl, rfl⟩ := hinj heq.symm; obtain ⟨hhi, hqs, hge⟩ := configCell_eq_some (hcell_eq _ _ hM)
      dsimp only [S, m] at hS2 hS ⊢
      have hhc := configCell_stepConfig_cases M (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t) i
      have hiS' : i.val + 1 < tower (k' + 1) (max 1 x.length) := hiS
      have h1 : decide (i.val = 0) = false := decide_eq_false (by omega)
      have h2 : decide (i.val + 1 = tower (k' + 1) (max 1 x.length)) = false := decide_eq_false (by omega)
      exact hnc_ne _ _ hN (by
        change configCell (M.stepConfig (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t)) i = _
        rw [hhc.1 hhi, h1, h2, hqs, hge])
    · obtain ⟨t, _, i, hi0, hiS, _, _, _, hsd, _, hM, hR, hN⟩ :=
        compIntWrap_match M x k' T hbl_lb (fun s hs => by
          rcases List.mem_flatMap.mp hs with ⟨qR, _, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨gR, _, h2⟩
          rcases List.mem_map.mp h2 with ⟨g, _, rfl⟩; exact ⟨_, _, _, rfl, hcell_lb _, hcell_lb _, hnc_lb _⟩) hmem
      rcases List.mem_flatMap.mp hsd with ⟨qR, _, h1⟩; rcases List.mem_flatMap.mp h1 with ⟨gR, _, h2⟩
      rcases List.mem_map.mp h2 with ⟨g, _, heq⟩
      have hinj : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : SFRegex (SM73Alpha K)},
          compSide k' a₁ b₁ c₁ = compSide k' a₂ b₂ c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := fun h => by
        simp only [compSide, SFRegex.concat.injEq, true_and] at h; exact ⟨h.1, h.2.1, h.2.2⟩
      obtain ⟨rfl, rfl, rfl⟩ := hinj heq.symm; obtain ⟨_, hg⟩ := configCell_eq_none (hcell_eq _ _ hM)
      obtain ⟨hhiR, hqR, hgR⟩ := configCell_eq_some (hcell_eq _ _ hR); dsimp only [S, m] at hS2 hS ⊢
      have hhc := configCell_stepConfig_cases M (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t) i
      exact hnc_ne _ _ hN (by
        change configCell (M.stepConfig (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t)) i = _
        rw [hhc.2.2.1 hiS hhiR, hhiR, hqR, hgR, hg])
    · rcases List.mem_flatMap.mp hI2 with ⟨qL, _, h1⟩; rcases List.mem_map.mp h1 with ⟨gL, _, rfl⟩
      obtain ⟨t, _, i, hi0, hiS, _, _, _, hsd, hL, hM, _, hN⟩ :=
        compIntWrap_match M x k' T (hcell_lb _) (fun s hs => by
          rcases List.mem_map.mp hs with ⟨g, _, rfl⟩; exact ⟨_, _, _, rfl, hcell_lb _, hbl_lb, hnc_lb _⟩) hmem
      rcases List.mem_map.mp hsd with ⟨g, _, heq⟩
      have hinj : ∀ {a₁ b₁ c₁ a₂ b₂ c₂ : SFRegex (SM73Alpha K)},
          compSide k' a₁ b₁ c₁ = compSide k' a₂ b₂ c₂ → a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := fun h => by
        simp only [compSide, SFRegex.concat.injEq, true_and] at h; exact ⟨h.1, h.2.1, h.2.2⟩
      obtain ⟨rfl, rfl, rfl⟩ := hinj heq.symm; obtain ⟨hhiL, hqL, hgL⟩ := configCell_eq_some (hcell_eq _ _ hL)
      obtain ⟨_, hg⟩ := configCell_eq_none (hcell_eq _ _ hM); dsimp only [S, m] at hS2 hS ⊢
      have hhc := configCell_stepConfig_cases M (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t) i
      exact hnc_ne _ _ hN (by
        change configCell (M.stepConfig (M.runConfig x (tower (k' + 1) (max 1 x.length)) hS t)) i = _
        rw [hhc.2.1 hi0 hhiL, hhiL, hqL, hgL, hg])
/-- Exact universality characterization of `nonAcceptingCompRegexWith M x k'` over `SM73Alpha (k' + 3)`: the regex is
  universal if and only if `M` does NOT accept `x` within space `tower (k' + 1) (max 1 x.length)`. -/
theorem nonAcceptingCompRegexWith_univ_iff (M : SM73TM) (x : List Bool) (k' : ℕ) :
    SFRegexUniversality (nonAcceptingCompRegexWith M x k') ↔
      ¬ M.acceptsInSpace x (tower (k' + 1) (max 1 x.length)) (tower_pos (Nat.le_max_left 1 x.length)) := by
  rw [SFRegexUniversality, Set.eq_univ_iff_forall]; constructor
  · intro huniv ⟨T, hacc⟩; exact compTrace_not_mem_compDefectClauses M x k' T hacc (huniv (compTrace M x k' T))
  · intro hno w; by_contra hnw; exact hno (not_mem_compDefectClauses_implies_accepts M x k' hnw)
/-- Exact universality characterization of `nonAcceptingCompRegexFive M x k'` over the fixed 5-symbol alphabet
  `FiveSym`: the regex is universal if and only if `M` does NOT accept `x` within space `tower (k' + 1) (max 1
  x.length)`. -/
theorem nonAcceptingCompRegexFive_univ_iff (M : SM73TM) (x : List Bool) (k' : ℕ) :
    SFRegexUniversality (nonAcceptingCompRegexFive M x k') ↔
      ¬ M.acceptsInSpace x (tower (k' + 1) (max 1 x.length)) (tower_pos (Nat.le_max_left 1 x.length)) := by
  rw [nonAcceptingCompRegexFive, compileToFive_univ_iff, nonAcceptingCompRegexWith_univ_iff]

/-!
## Section 4: Theorem 2 (`FinRegex` Inequivalence `NP`-Completeness) and the 3-Tier Regex Ladder
-/
/-- Every word accepted by a finite `{∪, ·}` regular expression `e : FinRegex α` has length at most `e.size`. -/
theorem finRegex_mem_length_le_size {α : Type*} (e : FinRegex α) :
    ∀ {w : List α}, w ∈ e.lang → w.length ≤ e.size := by
  induction e with
  | empty => intro _ hw; exact nomatch hw
  | epsilon => intro w hw; simp only [FinRegex.lang, Set.mem_singleton_iff] at hw; subst hw; simp [FinRegex.size]
  | char _ => intro w hw; simp only [FinRegex.lang, Set.mem_singleton_iff] at hw; subst hw; simp [FinRegex.size]
  | union e₁ e₂ ih₁ ih₂ =>
      intro w hw; rcases hw with h₁ | h₂
      · have := ih₁ h₁; simp only [FinRegex.size]; omega
      · have := ih₂ h₂; simp only [FinRegex.size]; omega
  | concat e₁ e₂ ih₁ ih₂ =>
      rintro _ ⟨u, v, hu, hv, rfl⟩; have := ih₁ hu; have := ih₂ hv
      simp only [List.length_append, FinRegex.size]; omega
/-- Executable recursive membership decider for `FinRegex α`. -/
def finMatches {α : Type*} [DecidableEq α] : FinRegex α → List α → Bool
  | .empty, _ => false
  | .epsilon, w => w.isEmpty
  | .char a, w => w == [a]
  | .union e₁ e₂, w => finMatches e₁ w || finMatches e₂ w
  | .concat e₁ e₂, w =>
      (List.range (w.length + 1)).any fun i => finMatches e₁ (w.take i) && finMatches e₂ (w.drop i)
/-- Exact correctness of `finMatches`: `finMatches e w = true ↔ w ∈ e.lang`. -/
@[simp] theorem finMatches_iff {α : Type*} [DecidableEq α] (e : FinRegex α) (w : List α) :
    finMatches e w = true ↔ w ∈ e.lang := by
  induction e generalizing w with
  | empty => simp [finMatches, FinRegex.lang]
  | epsilon => cases w <;> simp [finMatches, FinRegex.lang]
  | char a => simp [finMatches, FinRegex.lang]
  | union e₁ e₂ ih₁ ih₂ => simp [finMatches, FinRegex.lang, ih₁, ih₂]
  | concat e₁ e₂ ih₁ ih₂ =>
      simp only [finMatches, FinRegex.lang, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, ih₁, ih₂, mem_langConcat]
      constructor
      · rintro ⟨i, _, hu, hv⟩; exact ⟨w.take i, w.drop i, hu, hv, List.take_append_drop i w⟩
      · rintro ⟨u, v, hu, hv, rfl⟩
        refine ⟨u.length, by simp; omega, ?_, ?_⟩
        · simpa using hu
        · simpa using hv
/-- Executable recursive membership decider for `SFRegex α`. -/
def sfMatches {α : Type*} [DecidableEq α] : SFRegex α → List α → Bool
  | .empty, _ => false
  | .epsilon, w => w.isEmpty
  | .char a, w => w == [a]
  | .union e₁ e₂, w => sfMatches e₁ w || sfMatches e₂ w
  | .concat e₁ e₂, w =>
      (List.range (w.length + 1)).any fun i => sfMatches e₁ (w.take i) && sfMatches e₂ (w.drop i)
  | .compl e, w => !(sfMatches e w)
/-- Exact correctness of `sfMatches`: `sfMatches e w = true ↔ w ∈ e.lang`. -/
@[simp] theorem sfMatches_iff {α : Type*} [DecidableEq α] (e : SFRegex α) (w : List α) :
    sfMatches e w = true ↔ w ∈ e.lang := by
  induction e generalizing w with
  | empty => simp [sfMatches, SFRegex.lang]
  | epsilon => cases w <;> simp [sfMatches, SFRegex.lang]
  | char a => simp [sfMatches, SFRegex.lang]
  | union e₁ e₂ ih₁ ih₂ => simp [sfMatches, SFRegex.lang, ih₁, ih₂]
  | concat e₁ e₂ ih₁ ih₂ =>
      simp only [sfMatches, SFRegex.lang, List.any_eq_true, List.mem_range,
        Bool.and_eq_true, ih₁, ih₂, mem_langConcat]
      constructor
      · rintro ⟨i, _, hu, hv⟩; exact ⟨w.take i, w.drop i, hu, hv, List.take_append_drop i w⟩
      · rintro ⟨u, v, hu, hv, rfl⟩
        refine ⟨u.length, by simp; omega, ?_, ?_⟩
        · simpa using hu
        · simpa using hv
  | compl e ih =>
      simp only [sfMatches, SFRegex.lang, Set.mem_compl_iff]; rw [Bool.not_eq_true', ← ih]; exact Bool.eq_false_iff
/-- **Short-Witness `NP` Containment for Finite `{∪, ·}` Inequivalence:** two finite regular expressions `e₁, e₂ :
  FinRegex α` denote distinct languages iff there exists a witness word `w` of length at most `max e₁.size e₂.size` on
  which `finMatches e₁ w != finMatches e₂ w`. -/
theorem finRegex_inequiv_iff_short_witness {α : Type*} [DecidableEq α] (e₁ e₂ : FinRegex α) : e₁.lang ≠ e₂.lang ↔
      ∃ w : List α, w.length ≤ max e₁.size e₂.size ∧ (finMatches e₁ w != finMatches e₂ w) = true := by
  constructor
  · intro hne
    have hex : ∃ w, ¬ (w ∈ e₁.lang ↔ w ∈ e₂.lang) := by
      by_contra hall; apply hne; ext w; exact Classical.not_not.mp fun hn => hall ⟨w, hn⟩
    obtain ⟨w, hw⟩ := hex
    by_cases h1 : w ∈ e₁.lang
    · have h2 : w ∉ e₂.lang := fun h2 => hw ⟨fun _ => h2, fun _ => h1⟩
      have hlen : w.length ≤ max e₁.size e₂.size := le_trans (finRegex_mem_length_le_size e₁ h1) (le_max_left _ _)
      have hm1 : finMatches e₁ w = true := (finMatches_iff e₁ w).mpr h1
      have hm2 : finMatches e₂ w = false := Bool.eq_false_iff.mpr fun ht => h2 ((finMatches_iff e₂ w).mp ht)
      exact ⟨w, hlen, by rw [hm1, hm2]; rfl⟩
    · have h2 : w ∈ e₂.lang := by
        by_contra h2; exact hw ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      have hlen : w.length ≤ max e₁.size e₂.size := le_trans (finRegex_mem_length_le_size e₂ h2) (le_max_right _ _)
      have hm1 : finMatches e₁ w = false := Bool.eq_false_iff.mpr fun ht => h1 ((finMatches_iff e₁ w).mp ht)
      have hm2 : finMatches e₂ w = true := (finMatches_iff e₂ w).mpr h2
      exact ⟨w, hlen, by rw [hm1, hm2]; rfl⟩
  · rintro ⟨w, _, hdiff⟩ heq; rw [bne_iff_ne] at hdiff; apply hdiff; cases hm2 : finMatches e₂ w
    · exact Bool.eq_false_iff.mpr fun hm1 => by
        have hw1 : w ∈ e₂.lang := heq ▸ (finMatches_iff e₁ w).mp hm1
        rw [(finMatches_iff e₂ w).mpr hw1] at hm2; exact nomatch hm2
    · exact (finMatches_iff e₁ w).mpr (heq.symm ▸ (finMatches_iff e₂ w).mp hm2)
/-- Exact coordinatewise characterization of `FinRegex.concatList rs` when each `r ∈ rs` matches singletons. -/
theorem mem_concatList_singletons {α : Type*} (rs : List (FinRegex α)) (P : FinRegex α → α → Prop)
    (hP : ∀ r ∈ rs, ∀ u, u ∈ r.lang ↔ ∃ a, u = [a] ∧ P r a) :
    ∀ w : List α, w ∈ (FinRegex.concatList rs).lang ↔
      ∃ hlen : w.length = rs.length, ∀ i (hi : i < rs.length),
        P rs[i] (w[i]'(by rw [hlen]; exact hi)) := by
  induction rs with
  | nil =>
      intro w; simp only [FinRegex.concatList, FinRegex.lang, Set.mem_singleton_iff, List.length_nil]
      exact ⟨fun h => by subst h; exact ⟨rfl, fun _ hi => nomatch hi⟩,
        fun ⟨hl, _⟩ => List.eq_nil_of_length_eq_zero hl⟩
  | cons r rs ih =>
      cases rs with
      | nil =>
          intro w; simp only [FinRegex.concatList, List.length_singleton]; rw [hP r List.mem_cons_self w]; constructor
          · rintro ⟨a, rfl, ha⟩
            exact ⟨rfl, fun i hi => by obtain rfl : i = 0 := (by omega); exact ha⟩
          · rintro ⟨hl, hall⟩
            rcases w with _ | ⟨a, _ | _⟩
            · simp at hl
            · exact ⟨a, rfl, hall 0 (by decide)⟩
            · simp at hl
      | cons r' rs' =>
          intro w; have ih' := ih (fun x hx => hP x (List.mem_cons_of_mem _ hx))
          simp only [FinRegex.concatList, FinRegex.lang, mem_langConcat]; constructor
          · rintro ⟨u, v, hu, hv, rfl⟩; obtain ⟨a, rfl, ha⟩ := (hP r List.mem_cons_self u).mp hu
            obtain ⟨hlv, hallv⟩ := (ih' v).mp hv
            refine ⟨by simp [hlv], fun i hi => ?_⟩
            cases i with
            | zero => exact ha
            | succ j => exact hallv j (Nat.lt_of_succ_lt_succ hi)
          · rintro ⟨hl, hall⟩
            rcases w with _ | ⟨a, v⟩
            · simp at hl
            · refine ⟨[a], v, (hP r List.mem_cons_self [a]).mpr ⟨a, rfl, hall 0 (by simp)⟩,
                (ih' v).mpr ⟨by simp at hl ⊢; omega, fun j hj => hall (j + 1) (Nat.succ_lt_succ hj)⟩, rfl⟩
/-- Finite `{∪, ·}` expression `(0 ∪ 1)^n` matching all `n`-bit words `{0, 1}^n`. -/
def anyBitPow (n : ℕ) : FinRegex Bool := FinRegex.concatList (List.replicate n (.union (.char false) (.char true)))
/-- Exact language of `anyBitPow n`: `{w : List Bool | w.length = n}`. -/
@[simp] theorem mem_anyBitPow_iff (n : ℕ) (w : List Bool) : w ∈ (anyBitPow n).lang ↔ w.length = n := by
  rw [anyBitPow, mem_concatList_singletons _ (fun _ _ => True)]
  · simp [List.length_replicate]
  · intro r hr u; rw [List.eq_of_mem_replicate hr]
    simp only [FinRegex.lang, Set.mem_union, Set.mem_singleton_iff, and_true]
    exact ⟨fun h => by rcases h with rfl | rfl <;> [exact ⟨false, rfl⟩; exact ⟨true, rfl⟩],
      fun ⟨b, hb⟩ => by subst hb; cases b <;> simp⟩
/-- Linear size bound `(anyBitPow n).size ≤ 4 * n + 1`. -/
theorem anyBitPow_size_le (n : ℕ) : (anyBitPow n).size ≤ 4 * n + 1 := by
  have h := FinRegex.concatList_size_le
    (es := List.replicate n (FinRegex.union (.char false) (.char true))) (B := 3)
    (fun e he => by rw [List.eq_of_mem_replicate he]; decide)
  dsimp only [anyBitPow]; simp only [List.length_replicate] at h; omega
/-- A 3-CNF literal `(var, polarity)` over `n` boolean variables. -/
abbrev Lit3 (n : ℕ) : Type := Fin n × Bool
/-- A 3-CNF clause `(l₁, l₂, l₃)` over `n` boolean variables. -/
abbrev Clause3 (n : ℕ) : Type := Lit3 n × Lit3 n × Lit3 n
/-- Truth value of a 3-CNF clause `c` under assignment `α : Fin n → Bool`. -/
def evalClause3 {n : ℕ} (c : Clause3 n) (α : Fin n → Bool) : Bool :=
  (α c.1.1 == c.1.2) || (α c.2.1.1 == c.2.1.2) || (α c.2.2.1 == c.2.2.2)
/-- Satisfiability of a 3-CNF formula `φ : List (Clause3 n)`. -/
def CNF3Sat (n : ℕ) (φ : List (Clause3 n)) : Prop := ∃ α : Fin n → Bool, ∀ c ∈ φ, evalClause3 c α = true
/-- Coordinate regex at index `j : Fin n` matching the single bit(s) compatible with falsifying `c`. -/
def coordFalsifyRegex {n : ℕ} (c : Clause3 n) (j : Fin n) : FinRegex Bool :=
  let lits : List (Lit3 n) := [c.1, c.2.1, c.2.2]; let needFalse : Bool := decide ((j, true) ∈ lits)
  let needTrue : Bool := decide ((j, false) ∈ lits)
  if needFalse && needTrue then .empty
  else if needFalse then .char false
  else if needTrue then .char true
  else .union (.char false) (.char true)
/-- Exact singleton-bit characterization of `coordFalsifyRegex c j`. -/
theorem coordFalsifyRegex_lang {n : ℕ} (c : Clause3 n) (j : Fin n) (u : List Bool) :
    u ∈ (coordFalsifyRegex c j).lang ↔
      ∃ b : Bool, u = [b] ∧
        ((j, true) ∈ [c.1, c.2.1, c.2.2] → b = false) ∧
        ((j, false) ∈ [c.1, c.2.1, c.2.2] → b = true) := by
  by_cases hF : (j, true) ∈ [c.1, c.2.1, c.2.2] <;>
    by_cases hT : (j, false) ∈ [c.1, c.2.1, c.2.2]
  · have hlhs : coordFalsifyRegex c j = .empty := by
      dsimp only [coordFalsifyRegex]; rw [decide_eq_true hF, decide_eq_true hT]; rfl
    rw [hlhs]
    exact ⟨(fun h => nomatch h), fun ⟨b, _, hb0, hb1⟩ => by
      have e0 := hb0 hF; have e1 := hb1 hT; rw [e0] at e1; exact Bool.false_ne_true e1⟩
  · have hlhs : coordFalsifyRegex c j = .char false := by
      dsimp only [coordFalsifyRegex]; rw [decide_eq_true hF, decide_eq_false hT]; rfl
    rw [hlhs]
    exact ⟨fun h => ⟨false, h, fun _ => rfl, fun hm => absurd hm hT⟩,
      fun ⟨b, hu, hb0, _⟩ => by rw [hu, hb0 hF]; rfl⟩
  · have hlhs : coordFalsifyRegex c j = .char true := by
      dsimp only [coordFalsifyRegex]; rw [decide_eq_false hF, decide_eq_true hT]; rfl
    rw [hlhs]
    exact ⟨fun h => ⟨true, h, fun hm => absurd hm hF, fun _ => rfl⟩,
      fun ⟨b, hu, _, hb1⟩ => by rw [hu, hb1 hT]; rfl⟩
  · have hlhs : coordFalsifyRegex c j = .union (.char false) (.char true) := by
      dsimp only [coordFalsifyRegex]; rw [decide_eq_false hF, decide_eq_false hT]; rfl
    rw [hlhs]
    exact ⟨fun h => by rcases h with h0 | h1
                       · exact ⟨false, h0, fun hm => absurd hm hF, fun hm => absurd hm hT⟩
                       · exact ⟨true, h1, fun hm => absurd hm hF, fun hm => absurd hm hT⟩,
      fun ⟨b, hu, _, _⟩ => by subst hu; cases b <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
/-- Constant AST size bound `(coordFalsifyRegex c j).size ≤ 3`. -/
theorem coordFalsifyRegex_size_le {n : ℕ} (c : Clause3 n) (j : Fin n) : (coordFalsifyRegex c j).size ≤ 3 := by
  dsimp only [coordFalsifyRegex]
  split_ifs <;> decide
/-- Finite `{∪, ·}` expression matching all `n`-bit strings `w` that falsify clause `c`. -/
def clauseFalsifyRegex {n : ℕ} (c : Clause3 n) : FinRegex Bool :=
  FinRegex.concatList ((List.finRange n).map (coordFalsifyRegex c))
/-- Linear AST size bound `(clauseFalsifyRegex c).size ≤ 4 * n + 1`. -/
theorem clauseFalsifyRegex_size_le {n : ℕ} (c : Clause3 n) : (clauseFalsifyRegex c).size ≤ 4 * n + 1 := by
  have h := FinRegex.concatList_size_le
    (es := (List.finRange n).map (coordFalsifyRegex c)) (B := 3)
    (fun e he => by rcases List.mem_map.mp he with ⟨j, _, rfl⟩; exact coordFalsifyRegex_size_le c j)
  dsimp only [clauseFalsifyRegex]; simp only [List.length_map, List.length_finRange] at h; omega
/-- `w ∈ (clauseFalsifyRegex c).lang` iff `w` has length `n` and falsifies `c`. -/
theorem mem_clauseFalsifyRegex_iff {n : ℕ} (c : Clause3 n) (w : List Bool) : w ∈ (clauseFalsifyRegex c).lang ↔
      ∃ hlen : w.length = n,
        evalClause3 c (fun j => w[j.val]'(by rw [hlen]; exact j.isLt)) = false := by
  have hgen : ∀ (js : List (Fin n)) (v : List Bool),
      v ∈ (FinRegex.concatList (js.map (coordFalsifyRegex c))).lang ↔
        ∃ hlen : v.length = js.length, ∀ k (hk : k < js.length),
          ((js[k], true) ∈ [c.1, c.2.1, c.2.2] → v[k]'(by rw [hlen]; exact hk) = false) ∧
          ((js[k], false) ∈ [c.1, c.2.1, c.2.2] → v[k]'(by rw [hlen]; exact hk) = true) := by
    intro js
    induction js with
    | nil =>
        intro v; simp only [List.map_nil, FinRegex.concatList, FinRegex.lang, Set.mem_singleton_iff, List.length_nil]
        exact ⟨fun h => by subst h; exact ⟨rfl, fun _ hk => nomatch hk⟩,
          fun ⟨hl, _⟩ => List.eq_nil_of_length_eq_zero hl⟩
    | cons j js ih =>
        cases js with
        | nil =>
            intro v; simp only [List.map_cons, List.map_nil, FinRegex.concatList, List.length_singleton]
            rw [coordFalsifyRegex_lang]; constructor
            · rintro ⟨b, rfl, h1, h2⟩
              exact ⟨rfl, fun k hk => by obtain rfl : k = 0 := (by omega); exact ⟨h1, h2⟩⟩
            · rintro ⟨hl, hall⟩
              rcases v with _ | ⟨b, _ | _⟩
              · simp at hl
              · have h0 := hall 0 (by decide); exact ⟨b, rfl, h0.1, h0.2⟩
              · simp at hl
        | cons j' js' =>
            intro v; simp only [List.map_cons, FinRegex.concatList, FinRegex.lang, mem_langConcat]; constructor
            · rintro ⟨u, rest, hu, hrest, rfl⟩; obtain ⟨b, rfl, hb1, hb2⟩ := (coordFalsifyRegex_lang c j u).mp hu
              obtain ⟨hlr, hallr⟩ := (ih rest).mp hrest
              refine ⟨by simp [hlr], fun k hk => ?_⟩
              cases k with
              | zero => exact ⟨hb1, hb2⟩
              | succ m => exact hallr m (Nat.lt_of_succ_lt_succ hk)
            · rintro ⟨hl, hall⟩
              rcases v with _ | ⟨b, rest⟩
              · simp at hl
              · have h0 := hall 0 (by simp)
                refine ⟨[b], rest, (coordFalsifyRegex_lang c j [b]).mpr
                  ⟨b, rfl, h0.1, h0.2⟩,
                  (ih rest).mpr ⟨by simp at hl ⊢; omega, fun m hm => hall (m + 1) (Nat.succ_lt_succ hm)⟩,
                  rfl⟩
  rw [clauseFalsifyRegex, hgen (List.finRange n) w]; simp only [List.length_finRange]
  refine exists_congr fun hlen => ?_; constructor
  · intro hall
    have hl_false : ∀ l ∈ [c.1, c.2.1, c.2.2],
        (w[l.1.val]'(by rw [hlen]; exact l.1.isLt) == l.2) = false := by
      intro ⟨j, pol⟩ hmem; have hj := hall j.val (by simp [j.isLt])
      have hfin_eq : (List.finRange n)[j.val]'(by simp [j.isLt]) = j := by ext; simp
      rw [hfin_eq] at hj; cases pol
      · rw [hj.2 hmem]; rfl
      · rw [hj.1 hmem]; rfl
    dsimp only [evalClause3]; rw [hl_false c.1 (by simp), hl_false c.2.1 (by simp), hl_false c.2.2 (by simp)]; rfl
  · intro heval k hk
    have hk_lt : k < n := by simpa using hk
    have hfin_eq : (List.finRange n)[k]'(by simp [hk_lt]) = ⟨k, hk_lt⟩ := by ext; simp
    rw [hfin_eq]; simp only [evalClause3, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at heval
    obtain ⟨⟨h1, h2⟩, h3⟩ := heval
    have hlit : ∀ l ∈ [c.1, c.2.1, c.2.2], w[l.1.val]'(by rw [hlen]; exact l.1.isLt) ≠ l.2 := by
      intro l hl; simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> assumption
    refine ⟨fun hm => ?_, fun hm => ?_⟩
    · have hne := hlit (⟨k, hk_lt⟩, true) hm; exact Bool.eq_false_iff.mpr hne
    · have hne := hlit (⟨k, hk_lt⟩, false) hm; cases hb : w[k]'(by rw [hlen]; exact hk)
      · exact absurd hb hne
      · rfl
/-- Polynomial-size finite `{∪, ·}` expression matching all `n`-bit assignments falsifying `φ`. -/
def cnf3ToFinRegex (n : ℕ) (φ : List (Clause3 n)) : FinRegex Bool := FinRegex.unionList (φ.map clauseFalsifyRegex)
/-- Polynomial AST size bound `O(|φ| · n)` for `cnf3ToFinRegex n φ`. -/
theorem cnf3ToFinRegex_size_le (n : ℕ) (φ : List (Clause3 n)) :
    (cnf3ToFinRegex n φ).size ≤ φ.length * (4 * n + 2) + 1 := by
  have h := FinRegex.unionList_size_le (es := φ.map clauseFalsifyRegex) (B := 4 * n + 1)
    (fun e he => by rcases List.mem_map.mp he with ⟨c, _, rfl⟩; exact clauseFalsifyRegex_size_le c)
  simpa [cnf3ToFinRegex] using h
/-- **Stockmeyer–Meyer 1973 Theorem 2 (`3-SAT → FinRegex` Inequivalence & `NP`-Completeness):** For every `n : ℕ` and
  3-CNF formula `φ : List (Clause3 n)`, `cnf3ToFinRegex n φ` has polynomial size `≤ |φ| · (4n + 2) + 1`, its language
  is a subset of `{0, 1}^n`, and `φ` is satisfiable iff `(cnf3ToFinRegex n φ).lang ≠ (anyBitPow n).lang` (witnessed by
  an `n`-bit string `w` with `finMatches (cnf3ToFinRegex n φ) w = false`). -/
theorem sm73_finite_regex_inequiv_np_complete (n : ℕ) (φ : List (Clause3 n)) :
    (cnf3ToFinRegex n φ).size ≤ φ.length * (4 * n + 2) + 1 ∧
    (cnf3ToFinRegex n φ).lang ⊆ (anyBitPow n).lang ∧
    (CNF3Sat n φ ↔ (cnf3ToFinRegex n φ).lang ≠ (anyBitPow n).lang) ∧
    ((cnf3ToFinRegex n φ).lang ≠ (anyBitPow n).lang ↔
      ∃ w : List Bool, w.length = n ∧ finMatches (cnf3ToFinRegex n φ) w = false) := by
  have hsub : (cnf3ToFinRegex n φ).lang ⊆ (anyBitPow n).lang := by
    intro w hw; rw [cnf3ToFinRegex, FinRegex.mem_unionList_lang] at hw
    rcases hw with ⟨_, ha, hwc⟩
    rcases List.mem_map.mp ha with ⟨c, _, rfl⟩
    obtain ⟨hlen, _⟩ := (mem_clauseFalsifyRegex_iff c w).mp hwc; exact (mem_anyBitPow_iff n w).mpr hlen
  have hwit : (cnf3ToFinRegex n φ).lang ≠ (anyBitPow n).lang ↔
      ∃ w : List Bool, w.length = n ∧ finMatches (cnf3ToFinRegex n φ) w = false := by
    constructor
    · intro hne
      have hnot_sup : ¬ (anyBitPow n).lang ⊆ (cnf3ToFinRegex n φ).lang :=
        fun hsup => hne (Set.Subset.antisymm hsub hsup)
      obtain ⟨w, hw_any, hw_not⟩ : ∃ w, w ∈ (anyBitPow n).lang ∧ w ∉ (cnf3ToFinRegex n φ).lang := by
        by_contra hall; apply hnot_sup; intro w hw; exact Classical.not_not.mp fun hn => hall ⟨w, hw, hn⟩
      exact ⟨w, (mem_anyBitPow_iff n w).mp hw_any,
        Bool.eq_false_iff.mpr fun ht => hw_not ((finMatches_iff _ w).mp ht)⟩
    · rintro ⟨w, hlen, hm_false⟩ heq
      have hw_in : w ∈ (cnf3ToFinRegex n φ).lang := heq ▸ (mem_anyBitPow_iff n w).mpr hlen
      rw [(finMatches_iff _ w).mpr hw_in] at hm_false
      exact nomatch hm_false
  refine ⟨cnf3ToFinRegex_size_le n φ, hsub, ?_, hwit⟩; rw [hwit]; constructor
  · rintro ⟨α, hsat⟩; let w := List.ofFn α; refine ⟨w, List.length_ofFn, Bool.eq_false_iff.mpr fun hm => ?_⟩
    have hw := (finMatches_iff _ w).mp hm; rw [cnf3ToFinRegex, FinRegex.mem_unionList_lang] at hw
    rcases hw with ⟨_, ha, hwc⟩
    rcases List.mem_map.mp ha with ⟨c, hc_mem, rfl⟩
    obtain ⟨_, hfalse⟩ := (mem_clauseFalsifyRegex_iff c w).mp hwc
    have hfn : (fun j : Fin n => w[j.val]'(by simp [w, j.isLt])) = α := by
      funext j; simp [w]
    rw [hfn, hsat c hc_mem] at hfalse
    exact nomatch hfalse
  · rintro ⟨w, hlen, hm_false⟩; refine ⟨fun j => w[j.val]'(by rw [hlen]; exact j.isLt), fun c hc => ?_⟩
    by_contra hnot_true
    have hfalse : evalClause3 c (fun j => w[j.val]'(by rw [hlen]; exact j.isLt)) = false :=
      Bool.eq_false_iff.mpr hnot_true
    have hw_c : w ∈ (clauseFalsifyRegex c).lang :=
      (mem_clauseFalsifyRegex_iff c w).mpr ⟨hlen, hfalse⟩
    have hw_u : w ∈ (cnf3ToFinRegex n φ).lang :=
      (FinRegex.mem_unionList_lang).mpr ⟨clauseFalsifyRegex c, List.mem_map.mpr ⟨c, hc, rfl⟩, hw_c⟩
    rw [(finMatches_iff _ w).mpr hw_u] at hm_false
    exact nomatch hm_false

/-! ### Subset Construction (`nfaToDFA`), `plainRegexToNFA`, `sfToNFA`, and the 3-Tier Ladder -/
/-- Rabin–Scott powerset determinization `SM73NFA α → SM73DFA α` (`2 ^ |Q|` states). -/
def nfaToDFA {α : Type*} (N : SM73NFA α) : SM73DFA α where
  Q := N.Q → Bool
  start := N.start
  step := fun S a q' => decide (∃ q : N.Q, S q = true ∧ N.step q a q' = true)
  accept := fun S => decide (∃ q : N.Q, S q = true ∧ N.accept q = true)
private theorem card_fin_arrow_bool : ∀ n : ℕ, Fintype.card (Fin n → Bool) = 2 ^ n
  | 0 => Fintype.card_eq_one_iff.mpr ⟨fun i => i.elim0, fun f => funext fun i => i.elim0⟩
  | n + 1 => by
      let eqv : (Fin (n + 1) → Bool) ≃ Bool × (Fin n → Bool) :=
        { toFun := fun f => (f 0, fun i => f i.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun f => funext fun i => by cases i using Fin.cases <;> rfl
          right_inv := fun p => Prod.ext rfl (funext fun _ => rfl) }
      rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_bool, card_fin_arrow_bool n,
        Nat.pow_succ, Nat.mul_comm]
/-- State count of `nfaToDFA N` is exactly `2 ^ Fintype.card N.Q`. -/
theorem card_nfaToDFA {α : Type*} (N : SM73NFA α) : Fintype.card (nfaToDFA N).Q = 2 ^ Fintype.card N.Q := by
  change Fintype.card (N.Q → Bool) = 2 ^ Fintype.card N.Q
  rw [Fintype.card_congr (Equiv.arrowCongr (Fintype.equivFin N.Q) (Equiv.refl Bool)),
    card_fin_arrow_bool]
/-- Subset-automaton run characterization for `nfaToDFA N`. -/
theorem nfaToDFA_run_iff {α : Type*} (N : SM73NFA α) : ∀ (w : List α) (S : N.Q → Bool) (qf : N.Q),
      (nfaToDFA N).run S w qf = true ↔ ∃ q0 : N.Q, S q0 = true ∧ N.runFrom q0 w qf
  | [], S, qf => by
      change S qf = true ↔ ∃ q0 : N.Q, S q0 = true ∧ q0 = qf
      exact ⟨fun h => ⟨qf, h, rfl⟩, fun ⟨_, h, heq⟩ => heq ▸ h⟩
  | a :: w, S, qf => by
      change (nfaToDFA N).run ((nfaToDFA N).step S a) w qf = true ↔
        ∃ q0 : N.Q, S q0 = true ∧ ∃ q1 : N.Q, N.step q0 a q1 = true ∧ N.runFrom q1 w qf
      rw [nfaToDFA_run_iff N w ((nfaToDFA N).step S a) qf]; constructor
      · rintro ⟨q1, hstep, hr⟩; have hstep' : ∃ q : N.Q, S q = true ∧ N.step q a q1 = true := of_decide_eq_true hstep
        obtain ⟨q0, hS, hst⟩ := hstep'; exact ⟨q0, hS, q1, hst, hr⟩
      · rintro ⟨q0, hS, q1, hst, hr⟩; exact ⟨q1, decide_eq_true ⟨q0, hS, hst⟩, hr⟩
/-- `nfaToDFA N` accepts the exact same language as `N`. -/
@[simp] theorem nfaToDFA_lang {α : Type*} (N : SM73NFA α) : (nfaToDFA N).lang = N.lang := by
  ext w
  dsimp only [SM73DFA.lang, nfaToDFA, SM73NFA.lang]; simp only [Set.mem_ofPred_eq, decide_eq_true_eq]; constructor
  · rintro ⟨qf, hrun, hacc⟩; obtain ⟨q0, hst, hr⟩ := (nfaToDFA_run_iff N w N.start qf).mp hrun
    exact ⟨q0, qf, hst, hacc, hr⟩
  · rintro ⟨q0, qf, hst, hacc, hr⟩; exact ⟨qf, (nfaToDFA_run_iff N w N.start qf).mpr ⟨q0, hst, hr⟩, hacc⟩
/-- State-preserving DFA complementation (`accept q ↦ !accept q`). -/
def dfaCompl {α : Type*} (D : SM73DFA α) : SM73DFA α where
  Q := D.Q
  start := D.start
  step := D.step
  accept := fun q => !(D.accept q)
private theorem card_dfaCompl {α : Type*} (D : SM73DFA α) : Fintype.card (dfaCompl D).Q = Fintype.card D.Q := rfl
private theorem dfaCompl_run {α : Type*} (D : SM73DFA α) : ∀ (w : List α) (q : D.Q), (dfaCompl D).run q w = D.run q w
  | [], _ => rfl
  | _ :: w, q => dfaCompl_run D w (D.step q _)
/-- `(dfaCompl D).lang = D.langᶜ` and state count is preserved. -/
@[simp] theorem dfaCompl_lang {α : Type*} (D : SM73DFA α) : (dfaCompl D).lang = (D.lang)ᶜ := by
  ext w
  change (!(D.accept ((dfaCompl D).run D.start w))) = true ↔ ¬ (D.accept (D.run D.start w) = true); rw [dfaCompl_run]
  cases D.accept (D.run D.start w) <;> decide
/-- 1-state NFA for `∅`. -/
def nfaEmpty (α : Type*) : SM73NFA α where
  Q := Fin 1
  start := fun _ => false
  step := fun _ _ _ => false
  accept := fun _ => false
private theorem nfaEmpty_spec (α : Type*) : (nfaEmpty α).lang = ∅ ∧ Fintype.card (nfaEmpty α).Q = 1 :=
  ⟨by ext w; simp [SM73NFA.lang, nfaEmpty],
   by change Fintype.card (Fin 1) = 1; exact Fintype.card_fin 1⟩
/-- 1-state NFA for `{[]}`. -/
def nfaEpsilon (α : Type*) : SM73NFA α where
  Q := Fin 1
  start := fun _ => true
  step := fun _ _ _ => false
  accept := fun _ => true
private theorem nfaEpsilon_spec (α : Type*) : (nfaEpsilon α).lang = {[]} ∧ Fintype.card (nfaEpsilon α).Q = 1 := by
  refine ⟨?_, by change Fintype.card (Fin 1) = 1; exact Fintype.card_fin 1⟩
  ext w; cases w with
  | nil =>
      change (∃ q0 qf : Fin 1, true = true ∧ true = true ∧ q0 = qf) ↔ [] = []
      exact ⟨fun _ => rfl, fun _ => ⟨0, 0, rfl, rfl, rfl⟩⟩
  | cons a u => simp [SM73NFA.lang, nfaEpsilon, SM73NFA.runFrom]
/-- 2-state NFA for `{[a₀]}`. -/
def nfaChar {α : Type*} [DecidableEq α] (a₀ : α) : SM73NFA α where
  Q := Bool
  start := fun q => !q
  step := fun q a q' => (!q) && q' && decide (a = a₀)
  accept := fun q => q
private theorem nfaChar_spec {α : Type*} [DecidableEq α] (a₀ : α) :
    (nfaChar a₀).lang = {[a₀]} ∧ Fintype.card (nfaChar a₀).Q = 2 := by
  refine ⟨?_, by change Fintype.card Bool = 2; exact Fintype.card_bool⟩
  ext w; rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
  · simp [SM73NFA.lang, nfaChar, SM73NFA.runFrom]
  · change (∃ q0 qf : Bool, (!q0) = true ∧ qf = true ∧
        ∃ q1 : Bool, ((!q0) && q1 && decide (a = a₀)) = true ∧ q1 = qf) ↔ [a] = [a₀]
    constructor
    · rintro ⟨q0, qf, _, _, q1, hstep, _⟩; simp only [Bool.and_eq_true, decide_eq_true_eq] at hstep; rw [hstep.2]
    · intro h; injection h with ha; subst ha
      exact ⟨false, true, rfl, rfl, true, by simp, rfl⟩
  · change (∃ q0 qf : Bool, (!q0) = true ∧ qf = true ∧
        ∃ q1 : Bool, ((!q0) && q1 && decide (a = a₀)) = true ∧
        ∃ q2 : Bool, ((!q1) && q2 && decide (b = a₀)) = true ∧ (nfaChar a₀).runFrom q2 u qf) ↔
      a :: b :: u = [a₀]
    constructor
    · rintro ⟨_, _, _, _, q1, h1, _, h2, _⟩; cases q1 <;> simp at h1 h2
    · intro h; cases h
/-- ε-free disjoint-sum NFA union (`|Q₁| + |Q₂|` states). -/
def nfaUnion {α : Type*} (N₁ N₂ : SM73NFA α) : SM73NFA α where
  Q := N₁.Q ⊕ N₂.Q
  start
    | Sum.inl q₁ => N₁.start q₁
    | Sum.inr q₂ => N₂.start q₂
  step
    | Sum.inl q₁, a, Sum.inl q₁' => N₁.step q₁ a q₁'
    | Sum.inr q₂, a, Sum.inr q₂' => N₂.step q₂ a q₂'
    | _, _, _ => false
  accept
    | Sum.inl q₁ => N₁.accept q₁
    | Sum.inr q₂ => N₂.accept q₂
private theorem nfaUnion_runFrom_inl {α : Type*} (N₁ N₂ : SM73NFA α) : ∀ (w : List α) (q₁ : N₁.Q) (q' : N₁.Q ⊕ N₂.Q),
      (nfaUnion N₁ N₂).runFrom (Sum.inl q₁) w q' ↔ ∃ q₁', q' = Sum.inl q₁' ∧ N₁.runFrom q₁ w q₁'
  | [], q₁, q' =>
      ⟨fun h => ⟨q₁, h.symm, rfl⟩, fun ⟨_, hq, h⟩ => hq.trans (congrArg Sum.inl h.symm) |>.symm⟩
  | a :: w, q₁, q' => by
      constructor
      · rintro ⟨q_mid, hst, hr⟩
        cases q_mid with
        | inr _ => simp [nfaUnion] at hst
        | inl q₁_mid =>
            obtain ⟨q₁', rfl, hr'⟩ := (nfaUnion_runFrom_inl N₁ N₂ w q₁_mid q').mp hr
            exact ⟨q₁', rfl, q₁_mid, hst, hr'⟩
      · rintro ⟨q₁', rfl, q₁_mid, hst, hr'⟩
        exact ⟨Sum.inl q₁_mid, hst, (nfaUnion_runFrom_inl N₁ N₂ w q₁_mid _).mpr ⟨q₁', rfl, hr'⟩⟩
private theorem nfaUnion_runFrom_inr {α : Type*} (N₁ N₂ : SM73NFA α) : ∀ (w : List α) (q₂ : N₂.Q) (q' : N₁.Q ⊕ N₂.Q),
      (nfaUnion N₁ N₂).runFrom (Sum.inr q₂) w q' ↔ ∃ q₂', q' = Sum.inr q₂' ∧ N₂.runFrom q₂ w q₂'
  | [], q₂, q' =>
      ⟨fun h => ⟨q₂, h.symm, rfl⟩, fun ⟨_, hq, h⟩ => hq.trans (congrArg Sum.inr h.symm) |>.symm⟩
  | a :: w, q₂, q' => by
      constructor
      · rintro ⟨q_mid, hst, hr⟩
        cases q_mid with
        | inl _ => simp [nfaUnion] at hst
        | inr q₂_mid =>
            obtain ⟨q₂', rfl, hr'⟩ := (nfaUnion_runFrom_inr N₁ N₂ w q₂_mid q').mp hr
            exact ⟨q₂', rfl, q₂_mid, hst, hr'⟩
      · rintro ⟨q₂', rfl, q₂_mid, hst, hr'⟩
        exact ⟨Sum.inr q₂_mid, hst, (nfaUnion_runFrom_inr N₁ N₂ w q₂_mid _).mpr ⟨q₂', rfl, hr'⟩⟩
private theorem nfaUnion_spec {α : Type*} (N₁ N₂ : SM73NFA α) : (nfaUnion N₁ N₂).lang = N₁.lang ∪ N₂.lang ∧
      Fintype.card (nfaUnion N₁ N₂).Q = Fintype.card N₁.Q + Fintype.card N₂.Q := by
  refine ⟨?_, by change Fintype.card (N₁.Q ⊕ N₂.Q) = _; exact Fintype.card_sum⟩
  ext w; constructor
  · rintro ⟨q0, qf, hst, hacc, hr⟩
    cases q0 with
    | inl q₁0 =>
        obtain ⟨q₁f, rfl, hr1⟩ := (nfaUnion_runFrom_inl N₁ N₂ w q₁0 qf).mp hr; exact Or.inl ⟨q₁0, q₁f, hst, hacc, hr1⟩
    | inr q₂0 =>
        obtain ⟨q₂f, rfl, hr2⟩ := (nfaUnion_runFrom_inr N₁ N₂ w q₂0 qf).mp hr; exact Or.inr ⟨q₂0, q₂f, hst, hacc, hr2⟩
  · rintro (⟨q₁0, q₁f, hst, hacc, hr1⟩ | ⟨q₂0, q₂f, hst, hacc, hr2⟩)
    · exact ⟨Sum.inl q₁0, Sum.inl q₁f, hst, hacc,
        (nfaUnion_runFrom_inl N₁ N₂ w q₁0 _).mpr ⟨q₁f, rfl, hr1⟩⟩
    · exact ⟨Sum.inr q₂0, Sum.inr q₂f, hst, hacc,
        (nfaUnion_runFrom_inr N₁ N₂ w q₂0 _).mpr ⟨q₂f, rfl, hr2⟩⟩
/-- ε-free NFA concatenation (`|Q₁| + |Q₂|` states). -/
def nfaConcat {α : Type*} (N₁ N₂ : SM73NFA α) : SM73NFA α where
  Q := N₁.Q ⊕ N₂.Q
  start
    | Sum.inl q₁ => N₁.start q₁
    | Sum.inr _ => false
  step
    | Sum.inl q₁, a, Sum.inl q₁' => N₁.step q₁ a q₁'
    | Sum.inl q₁, a, Sum.inr q₂' =>
        N₁.accept q₁ && decide (∃ q₂0 : N₂.Q, N₂.start q₂0 = true ∧ N₂.step q₂0 a q₂' = true)
    | Sum.inr q₂, a, Sum.inr q₂' => N₂.step q₂ a q₂'
    | Sum.inr _, _, Sum.inl _ => false
  accept
    | Sum.inl q₁ => N₁.accept q₁ && decide (∃ q₂ : N₂.Q, N₂.start q₂ = true ∧ N₂.accept q₂ = true)
    | Sum.inr q₂ => N₂.accept q₂
private theorem nfaConcat_runFrom_inr {α : Type*} (N₁ N₂ : SM73NFA α) : ∀ (w : List α) (q₂ : N₂.Q) (q' : N₁.Q ⊕ N₂.Q),
      (nfaConcat N₁ N₂).runFrom (Sum.inr q₂) w q' ↔ ∃ q₂', q' = Sum.inr q₂' ∧ N₂.runFrom q₂ w q₂'
  | [], q₂, q' =>
      ⟨fun h => ⟨q₂, h.symm, rfl⟩, fun ⟨_, hq, h⟩ => hq.trans (congrArg Sum.inr h.symm) |>.symm⟩
  | a :: w, q₂, q' => by
      constructor
      · rintro ⟨q_mid, hst, hr⟩
        cases q_mid with
        | inl _ => simp [nfaConcat] at hst
        | inr q₂_mid =>
            obtain ⟨q₂', rfl, hr'⟩ := (nfaConcat_runFrom_inr N₁ N₂ w q₂_mid q').mp hr
            exact ⟨q₂', rfl, q₂_mid, hst, hr'⟩
      · rintro ⟨q₂', rfl, q₂_mid, hst, hr'⟩
        exact ⟨Sum.inr q₂_mid, hst, (nfaConcat_runFrom_inr N₁ N₂ w q₂_mid _).mpr ⟨q₂', rfl, hr'⟩⟩
private theorem nfaConcat_runFrom_inl {α : Type*} (N₁ N₂ : SM73NFA α) : ∀ (w : List α) (q₁ : N₁.Q) (q' : N₁.Q ⊕ N₂.Q),
      (nfaConcat N₁ N₂).runFrom (Sum.inl q₁) w q' ↔
        (∃ q₁', q' = Sum.inl q₁' ∧ N₁.runFrom q₁ w q₁') ∨
        (∃ u b v q₁f q₂0 q₂1 q₂',
          w = u ++ b :: v ∧ q' = Sum.inr q₂' ∧
          N₁.runFrom q₁ u q₁f ∧ N₁.accept q₁f = true ∧
          N₂.start q₂0 = true ∧ N₂.step q₂0 b q₂1 = true ∧ N₂.runFrom q₂1 v q₂')
  | [], q₁, q' => by
      constructor
      · intro h; exact Or.inl ⟨q₁, h.symm, rfl⟩
      · rintro (⟨_, hq, h⟩ | ⟨u, _, _, _, _, _, _, heq, _⟩)
        · exact hq.trans (congrArg Sum.inl h.symm) |>.symm
        · cases u <;> simp at heq
  | a :: w, q₁, q' => by
      constructor
      · rintro ⟨q_mid, hst, hr⟩
        cases q_mid with
        | inl q₁_mid =>
            rcases (nfaConcat_runFrom_inl N₁ N₂ w q₁_mid q').mp hr with
              ⟨q₁', rfl, hr1⟩ | ⟨u, b, v, q₁f, q₂0, q₂1, q₂', rfl, rfl, hr1, hacc1, hs2, hst2, hr2⟩
            · exact Or.inl ⟨q₁', rfl, q₁_mid, hst, hr1⟩
            · exact Or.inr ⟨a :: u, b, v, q₁f, q₂0, q₂1, q₂', rfl, rfl,
                ⟨q₁_mid, hst, hr1⟩, hacc1, hs2, hst2, hr2⟩
        | inr q₂1 =>
            simp only [nfaConcat, Bool.and_eq_true, decide_eq_true_eq] at hst; obtain ⟨hacc1, q₂0, hs2, hst2⟩ := hst
            obtain ⟨q₂', rfl, hr2⟩ := (nfaConcat_runFrom_inr N₁ N₂ w q₂1 q').mp hr
            exact Or.inr ⟨[], a, w, q₁, q₂0, q₂1, q₂', rfl, rfl, rfl, hacc1, hs2, hst2, hr2⟩
      · rintro (⟨q₁', rfl, q₁_mid, hst, hr1⟩ |
          ⟨u, b, v, q₁f, q₂0, q₂1, q₂', heq, rfl, hr1, hacc1, hs2, hst2, hr2⟩)
        · exact ⟨Sum.inl q₁_mid, hst,
            (nfaConcat_runFrom_inl N₁ N₂ w q₁_mid _).mpr (Or.inl ⟨q₁', rfl, hr1⟩)⟩
        · cases u with
          | nil =>
              simp only [List.nil_append, List.cons.injEq] at heq; obtain ⟨hab, hvw⟩ := heq; subst hab hvw
              obtain rfl : q₁ = q₁f := hr1
              refine ⟨Sum.inr q₂1, ?_, (nfaConcat_runFrom_inr N₁ N₂ w q₂1 _).mpr ⟨q₂', rfl, hr2⟩⟩
              simp only [nfaConcat, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hacc1, q₂0, hs2, hst2⟩
          | cons a' u' =>
              simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨ha', hw'⟩ := heq; subst ha' hw'
              obtain ⟨q₁_mid, hst1, hr1'⟩ := hr1
              exact ⟨Sum.inl q₁_mid, hst1, (nfaConcat_runFrom_inl N₁ N₂ (u' ++ b :: v) q₁_mid _).mpr
                (Or.inr ⟨u', b, v, q₁f, q₂0, q₂1, q₂', rfl, rfl, hr1', hacc1, hs2, hst2, hr2⟩)⟩
private theorem nfaConcat_spec {α : Type*} (N₁ N₂ : SM73NFA α) : (nfaConcat N₁ N₂).lang = langConcat N₁.lang N₂.lang ∧
      Fintype.card (nfaConcat N₁ N₂).Q = Fintype.card N₁.Q + Fintype.card N₂.Q := by
  refine ⟨?_, by change Fintype.card (N₁.Q ⊕ N₂.Q) = _; exact Fintype.card_sum⟩
  ext w; constructor
  · rintro ⟨q0, qf, hst, hacc, hr⟩
    cases q0 with
    | inr _ => simp [nfaConcat] at hst
    | inl q₁0 =>
        rcases (nfaConcat_runFrom_inl N₁ N₂ w q₁0 qf).mp hr with
          ⟨q₁f, rfl, hr1⟩ | ⟨u, b, v, q₁f, q₂0, q₂1, q₂f, rfl, rfl, hr1, hacc1, hs2, hst2, hr2⟩
        · simp only [nfaConcat, Bool.and_eq_true, decide_eq_true_eq] at hacc; obtain ⟨hacc1, q₂, hs2, hacc2⟩ := hacc
          exact ⟨w, [], ⟨q₁0, q₁f, hst, hacc1, hr1⟩, ⟨q₂, q₂, hs2, hacc2, rfl⟩, by simp⟩
        · exact ⟨u, b :: v, ⟨q₁0, q₁f, hst, hacc1, hr1⟩, ⟨q₂0, q₂f, hs2, hacc, q₂1, hst2, hr2⟩, rfl⟩
  · rintro ⟨u, v, ⟨q₁0, q₁f, hs1, hacc1, hr1⟩, ⟨q₂0, q₂f, hs2, hacc2, hr2⟩, rfl⟩
    cases v with
    | nil =>
        obtain rfl : q₂0 = q₂f := hr2; refine ⟨Sum.inl q₁0, Sum.inl q₁f, hs1, ?_, ?_⟩
        · simp only [nfaConcat, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨hacc1, q₂0, hs2, hacc2⟩
        · rw [List.append_nil]; exact (nfaConcat_runFrom_inl N₁ N₂ u q₁0 _).mpr (Or.inl ⟨q₁f, rfl, hr1⟩)
    | cons b v' =>
        obtain ⟨q₂1, hst2, hr2'⟩ := hr2
        exact ⟨Sum.inl q₁0, Sum.inr q₂f, hs1, hacc2,
          (nfaConcat_runFrom_inl N₁ N₂ (u ++ b :: v') q₁0 _).mpr
            (Or.inr ⟨u, b, v', q₁f, q₂0, q₂1, q₂f, rfl, rfl, hr1, hacc1, hs2, hst2, hr2'⟩)⟩
/-- ε-free Kleene-star NFA (`1 + |Q|` states). -/
def nfaStar {α : Type*} (N : SM73NFA α) : SM73NFA α where
  Q := Unit ⊕ N.Q
  start
    | Sum.inl () => true
    | Sum.inr _ => false
  step
    | Sum.inl (), a, Sum.inr q' =>
        decide (∃ q0 : N.Q, N.start q0 = true ∧ N.step q0 a q' = true)
    | Sum.inr q, a, Sum.inr q' =>
        N.step q a q' ||
          (N.accept q && decide (∃ q0 : N.Q, N.start q0 = true ∧ N.step q0 a q' = true))
    | _, _, Sum.inl () => false
  accept
    | Sum.inl () => true
    | Sum.inr q => N.accept q
private theorem cons_mem_langStar_iff {α : Type*} {L : Set (List α)} (a : α) (w : List α) :
    a :: w ∈ langStar L ↔ ∃ u v, w = u ++ v ∧ a :: u ∈ L ∧ v ∈ langStar L := by
  constructor
  · rintro ⟨n, hn⟩
    induction n generalizing a w with
    | zero => simp [langPow] at hn
    | succ n ih =>
        obtain ⟨x, y, hx, hy, heq⟩ := hn
        cases x with
        | nil =>
            simp only [List.nil_append] at heq; subst heq; exact ih a w hy
        | cons b u =>
            simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
            exact ⟨u, y, rfl, hx, ⟨n, hy⟩⟩
  · rintro ⟨u, v, rfl, hu, hv⟩; have h1 : a :: u ∈ langStar L := ⟨1, a :: u, [], hu, rfl, List.append_nil _⟩
    exact append_mem_langStar h1 hv
private theorem nfaStar_runFrom_inr_accept_iff {α : Type*} (N : SM73NFA α) : ∀ (w : List α) (q : N.Q),
      (∃ qf : N.Q, (nfaStar N).runFrom (Sum.inr q) w (Sum.inr qf) ∧ N.accept qf = true) ↔
        ∃ u v, w = u ++ v ∧ (∃ qf1, N.runFrom q u qf1 ∧ N.accept qf1 = true) ∧ v ∈ langStar N.lang
  | [], q => by
      constructor
      · rintro ⟨qf, h, hacc⟩
        injection h with hq; subst hq
        exact ⟨[], [], rfl, ⟨q, rfl, hacc⟩, ⟨0, rfl⟩⟩
      · rintro ⟨u, v, heq, ⟨qf1, hr1, hacc1⟩, _⟩; have hu0 : u = [] := (List.append_eq_nil_iff.mp heq.symm).1
        subst hu0; obtain rfl : q = qf1 := hr1; exact ⟨q, rfl, hacc1⟩
  | a :: w, q => by
      constructor
      · rintro ⟨qf, ⟨q_mid, hst, hr⟩, hacc⟩
        cases q_mid with
        | inl u0 => cases u0; simp [nfaStar] at hst
        | inr q1 =>
            obtain ⟨u', v, rfl, ⟨qf1, hr1, hacc1⟩, hv⟩ :=
              (nfaStar_runFrom_inr_accept_iff N w q1).mp ⟨qf, hr, hacc⟩
            simp only [nfaStar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hst
            rcases hst with hstep | ⟨hacc_q, q0, hs0, hst0⟩
            · exact ⟨a :: u', v, rfl, ⟨qf1, ⟨q1, hstep, hr1⟩, hacc1⟩, hv⟩
            · refine ⟨[], (a :: u') ++ v, rfl, ⟨q, rfl, hacc_q⟩, ?_⟩
              exact (cons_mem_langStar_iff a (u' ++ v)).mpr
                ⟨u', v, rfl, ⟨q0, qf1, hs0, hacc1, q1, hst0, hr1⟩, hv⟩
      · rintro ⟨u, v, heq, ⟨qf1, hr1, hacc1⟩, hv⟩
        cases u with
        | nil =>
            simp only [List.nil_append] at heq; subst heq; obtain rfl : q = qf1 := hr1
            obtain ⟨u1, v1, rfl, ⟨q0, qf2, hs0, hacc2, q1, hst0, hr2⟩, hv1⟩ :=
              (cons_mem_langStar_iff a w).mp hv
            obtain ⟨qf, hr_star, hacc_f⟩ := (nfaStar_runFrom_inr_accept_iff N (u1 ++ v1) q1).mpr
              ⟨u1, v1, rfl, ⟨qf2, hr2, hacc2⟩, hv1⟩
            refine ⟨qf, ⟨Sum.inr q1, ?_, hr_star⟩, hacc_f⟩
            simp only [nfaStar, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
            exact Or.inr ⟨hacc1, q0, hs0, hst0⟩
        | cons a' u' =>
            simp only [List.cons_append, List.cons.injEq] at heq; obtain ⟨rfl, rfl⟩ := heq
            obtain ⟨q1, hst1, hr1'⟩ := hr1
            obtain ⟨qf, hr_star, hacc_f⟩ := (nfaStar_runFrom_inr_accept_iff N (u' ++ v) q1).mpr
              ⟨u', v, rfl, ⟨qf1, hr1', hacc1⟩, hv⟩
            refine ⟨qf, ⟨Sum.inr q1, ?_, hr_star⟩, hacc_f⟩; simp only [nfaStar, Bool.or_eq_true]; exact Or.inl hst1
private theorem nfaStar_spec {α : Type*} (N : SM73NFA α) : (nfaStar N).lang = langStar N.lang ∧
      Fintype.card (nfaStar N).Q = 1 + Fintype.card N.Q := by
  refine ⟨?_, by change Fintype.card (Unit ⊕ N.Q) = _; rw [Fintype.card_sum, Fintype.card_unit]⟩
  ext w; cases w with
  | nil =>
      constructor
      · intro _; exact ⟨0, rfl⟩
      · intro _; exact ⟨Sum.inl (), Sum.inl (), rfl, rfl, rfl⟩
  | cons a w =>
      rw [cons_mem_langStar_iff]; constructor
      · rintro ⟨q0, qf, hst, hacc, q_mid, hstep, hr⟩
        cases q0 with
        | inr _ => simp [nfaStar] at hst
        | inl u0 =>
            cases u0
            cases q_mid with
            | inl u1 => cases u1; simp [nfaStar] at hstep
            | inr q1 =>
                cases qf with
                | inl u2 =>
                    cases u2
                    have hno : ∀ (v : List α) (q : N.Q), ¬ (nfaStar N).runFrom (Sum.inr q) v (Sum.inl ()) := by
                      intro v; induction v with
                      | nil => intro _ h; exact nomatch h
                      | cons b v ih =>
                          intro q ⟨qm, hs, hr'⟩
                          cases qm with
                          | inl u3 => cases u3; simp [nfaStar] at hs
                          | inr q2 => exact ih q2 hr'
                    exact absurd hr (hno w q1)
                | inr qf' =>
                    simp only [nfaStar, decide_eq_true_eq] at hstep; obtain ⟨q0', hs0, hst0⟩ := hstep
                    obtain ⟨u, v, rfl, ⟨qf1, hr1, hacc1⟩, hv⟩ :=
                      (nfaStar_runFrom_inr_accept_iff N w q1).mp ⟨qf', hr, hacc⟩
                    exact ⟨u, v, rfl, ⟨q0', qf1, hs0, hacc1, q1, hst0, hr1⟩, hv⟩
      · rintro ⟨u, v, rfl, ⟨q0, qf1, hs0, hacc1, q1, hst0, hr1⟩, hv⟩
        obtain ⟨qf, hr_star, hacc_f⟩ := (nfaStar_runFrom_inr_accept_iff N (u ++ v) q1).mpr
          ⟨u, v, rfl, ⟨qf1, hr1, hacc1⟩, hv⟩
        refine ⟨Sum.inl (), Sum.inr qf, rfl, hacc_f, Sum.inr q1, ?_, hr_star⟩; simp only [nfaStar, decide_eq_true_eq]
        exact ⟨q0, hs0, hst0⟩
/-- Constructive linear-state NFA compilation of `PlainRegex α` (`≤ 2 * e.size` states). -/
def plainRegexToNFA {α : Type*} [DecidableEq α] : PlainRegex α → SM73NFA α
  | .empty => nfaEmpty α
  | .epsilon => nfaEpsilon α
  | .char a => nfaChar a
  | .union e₁ e₂ => nfaUnion (plainRegexToNFA e₁) (plainRegexToNFA e₂)
  | .concat e₁ e₂ => nfaConcat (plainRegexToNFA e₁) (plainRegexToNFA e₂)
  | .star e => nfaStar (plainRegexToNFA e)
/-- `plainRegexToNFA e` accepts `e.lang` with at most `2 * e.size` states. -/
theorem plainRegexToNFA_spec {α : Type*} [DecidableEq α] (e : PlainRegex α) :
    (plainRegexToNFA e).lang = e.lang ∧ Fintype.card (plainRegexToNFA e).Q ≤ 2 * e.size := by
  induction e with
  | empty =>
      obtain ⟨hl, hc⟩ := nfaEmpty_spec α; refine ⟨hl, ?_⟩; change Fintype.card (nfaEmpty α).Q ≤ 2 * 1; rw [hc]; decide
  | epsilon =>
      obtain ⟨hl, hc⟩ := nfaEpsilon_spec α; refine ⟨hl, ?_⟩
      change Fintype.card (nfaEpsilon α).Q ≤ 2 * 1; rw [hc]; decide
  | char a =>
      obtain ⟨hl, hc⟩ := nfaChar_spec a; refine ⟨hl, ?_⟩; change Fintype.card (nfaChar a).Q ≤ 2 * 1; rw [hc]
  | union e₁ e₂ ih₁ ih₂ =>
      obtain ⟨hl, hc⟩ := nfaUnion_spec (plainRegexToNFA e₁) (plainRegexToNFA e₂)
      refine ⟨by simp [plainRegexToNFA, hl, PlainRegex.lang, ih₁.1, ih₂.1], ?_⟩
      change Fintype.card (nfaUnion (plainRegexToNFA e₁) (plainRegexToNFA e₂)).Q ≤ 2 * (1 + e₁.size + e₂.size)
      rw [hc]; have := ih₁.2; have := ih₂.2; omega
  | concat e₁ e₂ ih₁ ih₂ =>
      obtain ⟨hl, hc⟩ := nfaConcat_spec (plainRegexToNFA e₁) (plainRegexToNFA e₂)
      refine ⟨by simp [plainRegexToNFA, hl, PlainRegex.lang, ih₁.1, ih₂.1], ?_⟩
      change Fintype.card (nfaConcat (plainRegexToNFA e₁) (plainRegexToNFA e₂)).Q ≤ 2 * (1 + e₁.size + e₂.size)
      rw [hc]; have := ih₁.2; have := ih₂.2; omega
  | star e ih =>
      obtain ⟨hl, hc⟩ := nfaStar_spec (plainRegexToNFA e)
      refine ⟨by simp [plainRegexToNFA, hl, PlainRegex.lang, ih.1], ?_⟩
      change Fintype.card (nfaStar (plainRegexToNFA e)).Q ≤ 2 * (1 + e.size); rw [hc]; have := ih.2; omega
/-- **Plain `{∪, ·, *}` Regular Expression Subset-Construction DFA & `PSPACE` Witness Bound:** Every `e : PlainRegex
  α` compiles to an equivalent `SM73DFA α` with at most `2 ^ (2 * e.size)` states, and whenever `e.lang ≠ Set.univ`,
  there exists a counterexample word `w ∉ e.lang` of length `< 2 ^ (2 * e.size)` (checkable in linear `O(e.size)`
  NFA-subset space). -/
theorem plainRegex_dfa_and_nonuniv_witness {α : Type*} [DecidableEq α] (e : PlainRegex α) :
    (∃ D : SM73DFA α, D.lang = e.lang ∧ Fintype.card D.Q ≤ 2 ^ (2 * e.size)) ∧
    (e.lang ≠ Set.univ ↔ ∃ w ∉ e.lang, w.length < 2 ^ (2 * e.size)) := by
  obtain ⟨hlang, hcard⟩ := plainRegexToNFA_spec e; let D := nfaToDFA (plainRegexToNFA e)
  have hD_lang : D.lang = e.lang := by simp [D, hlang]
  have hD_card : Fintype.card D.Q ≤ 2 ^ (2 * e.size) := by
    rw [card_nfaToDFA]; exact Nat.pow_le_pow_right (by decide) hcard
  refine ⟨⟨D, hD_lang, hD_card⟩, ?_⟩; constructor
  · intro hne
    have hne_c : (dfaCompl D).lang.Nonempty := by
      rw [dfaCompl_lang, hD_lang]; by_contra hall_empty; apply hne; ext x; simp only [Set.mem_univ, iff_true]
      exact Classical.not_not.mp fun hx => hall_empty ⟨x, hx⟩
    obtain ⟨w, hw, hlen⟩ := (dfaCompl D).exists_short_word_lt_card hne_c
    rw [dfaCompl_lang, hD_lang, Set.mem_compl_iff] at hw; exact ⟨w, hw, lt_of_lt_of_le hlen hD_card⟩
  · rintro ⟨w, hw, _⟩ heq; exact hw (heq ▸ Set.mem_univ w)
/-- Strict right-argument monotonicity `m₁ < m₂ → tower k m₁ < tower k m₂`. -/
theorem tower_strict_mono_right : ∀ (k : ℕ) {m₁ m₂ : ℕ}, m₁ < m₂ → tower k m₁ < tower k m₂
  | 0, _, _, h => h
  | k + 1, _, _, h => Nat.pow_lt_pow_right (by decide) (tower_strict_mono_right k h)
/-- Tower sum absorption `tower d a + tower d b ≤ tower d (a + b + 2)`. -/
theorem tower_add_le : ∀ (d a b : ℕ), tower d a + tower d b ≤ tower d (a + b + 2)
  | 0, a, b => by simp [tower_zero]
  | k + 1, a, b => by
      have ha : tower k a + 1 ≤ tower k (a + b + 2) :=
        tower_strict_mono_right k (by omega)
      have hb : tower k b + 1 ≤ tower k (a + b + 2) :=
        tower_strict_mono_right k (by omega)
      let W := tower k (a + b + 2)
      have hW : 1 ≤ W := by dsimp only [W]; omega
      have h1 : 2 ^ tower k a ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by decide) (by dsimp [W]; omega)
      have h2 : 2 ^ tower k b ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by decide) (by dsimp [W]; omega)
      have hpow : 2 ^ (W - 1) + 2 ^ (W - 1) = 2 ^ W := by
        conv_rhs => rw [← Nat.sub_add_cancel hW, Nat.pow_succ]
        omega
      calc tower (k + 1) a + tower (k + 1) b
          = 2 ^ tower k a + 2 ^ tower k b := rfl
        _ ≤ 2 ^ (W - 1) + 2 ^ (W - 1) := Nat.add_le_add h1 h2
        _ = 2 ^ W := hpow
/-- Inductive NFA compilation of `SFRegex α` with `≤ tower e.negDepth (2 * e.size)` states. -/
def sfToNFA {α : Type*} [DecidableEq α] : SFRegex α → SM73NFA α
  | .empty => nfaEmpty α
  | .epsilon => nfaEpsilon α
  | .char a => nfaChar a
  | .union e₁ e₂ => nfaUnion (sfToNFA e₁) (sfToNFA e₂)
  | .concat e₁ e₂ => nfaConcat (sfToNFA e₁) (sfToNFA e₂)
  | .compl e => (dfaCompl (nfaToDFA (sfToNFA e))).toNFA
/-- `sfToNFA e` accepts `e.lang` with at most `tower e.negDepth (2 * e.size)` states. -/
theorem sfToNFA_spec {α : Type*} [DecidableEq α] (e : SFRegex α) :
    (sfToNFA e).lang = e.lang ∧ Fintype.card (sfToNFA e).Q ≤ tower e.negDepth (2 * e.size) := by
  induction e with
  | empty =>
      obtain ⟨hl, hc⟩ := nfaEmpty_spec α; refine ⟨hl, ?_⟩; change Fintype.card (nfaEmpty α).Q ≤ 2; rw [hc]; decide
  | epsilon =>
      obtain ⟨hl, hc⟩ := nfaEpsilon_spec α; refine ⟨hl, ?_⟩; change Fintype.card (nfaEpsilon α).Q ≤ 2; rw [hc]; decide
  | char a =>
      obtain ⟨hl, hc⟩ := nfaChar_spec a; refine ⟨hl, ?_⟩; change Fintype.card (nfaChar a).Q ≤ 2; rw [hc]
  | union e₁ e₂ ih₁ ih₂ =>
      obtain ⟨hl, hc⟩ := nfaUnion_spec (sfToNFA e₁) (sfToNFA e₂)
      refine ⟨by simp [sfToNFA, hl, SFRegex.lang, ih₁.1, ih₂.1], ?_⟩
      let d := max e₁.negDepth e₂.negDepth
      change Fintype.card (nfaUnion (sfToNFA e₁) (sfToNFA e₂)).Q ≤ tower d (2 * (1 + e₁.size + e₂.size)); rw [hc]
      have h1 : Fintype.card (sfToNFA e₁).Q ≤ tower d (2 * e₁.size) :=
        le_trans ih₁.2 (tower_mono_left (le_max_left _ _) _)
      have h2 : Fintype.card (sfToNFA e₂).Q ≤ tower d (2 * e₂.size) :=
        le_trans ih₂.2 (tower_mono_left (le_max_right _ _) _)
      rw [show 2 * (1 + e₁.size + e₂.size) = 2 * e₁.size + 2 * e₂.size + 2 by omega]
      exact le_trans (Nat.add_le_add h1 h2) (tower_add_le d (2 * e₁.size) (2 * e₂.size))
  | concat e₁ e₂ ih₁ ih₂ =>
      obtain ⟨hl, hc⟩ := nfaConcat_spec (sfToNFA e₁) (sfToNFA e₂)
      refine ⟨by simp [sfToNFA, hl, SFRegex.lang, ih₁.1, ih₂.1], ?_⟩
      let d := max e₁.negDepth e₂.negDepth
      change Fintype.card (nfaConcat (sfToNFA e₁) (sfToNFA e₂)).Q ≤ tower d (2 * (1 + e₁.size + e₂.size)); rw [hc]
      have h1 : Fintype.card (sfToNFA e₁).Q ≤ tower d (2 * e₁.size) :=
        le_trans ih₁.2 (tower_mono_left (le_max_left _ _) _)
      have h2 : Fintype.card (sfToNFA e₂).Q ≤ tower d (2 * e₂.size) :=
        le_trans ih₂.2 (tower_mono_left (le_max_right _ _) _)
      rw [show 2 * (1 + e₁.size + e₂.size) = 2 * e₁.size + 2 * e₂.size + 2 by omega]
      exact le_trans (Nat.add_le_add h1 h2) (tower_add_le d (2 * e₁.size) (2 * e₂.size))
  | compl e ih =>
      have hlang : ((dfaCompl (nfaToDFA (sfToNFA e))).toNFA).lang = (e.lang)ᶜ := by
        rw [SM73DFA.toNFA_lang, dfaCompl_lang, nfaToDFA_lang, ih.1]
      have hcard : Fintype.card ((dfaCompl (nfaToDFA (sfToNFA e))).toNFA).Q ≤
          tower (e.negDepth + 1) (2 * (1 + e.size)) := by
        change Fintype.card (nfaToDFA (sfToNFA e)).Q ≤ 2 ^ tower e.negDepth (2 * (1 + e.size)); rw [card_nfaToDFA]
        exact Nat.pow_le_pow_right (by decide)
          (le_trans ih.2 (tower_mono_right e.negDepth (by omega)))
      exact ⟨hlang, hcard⟩
/-- Constructive iterated-powerset DFA compilation of `SFRegex α` (`≤ tower (e.negDepth + 1) (2 * e.size)` states). -/
def sfRegexToDFA {α : Type*} [DecidableEq α] (e : SFRegex α) : SM73DFA α := nfaToDFA (sfToNFA e)
/-- `sfRegexToDFA e` accepts `e.lang` with at most `tower (e.negDepth + 1) (2 * e.size)` states. -/
theorem sfRegexToDFA_spec {α : Type*} [DecidableEq α] (e : SFRegex α) : (sfRegexToDFA e).lang = e.lang ∧
      Fintype.card (sfRegexToDFA e).Q ≤ tower (e.negDepth + 1) (2 * e.size) := by
  obtain ⟨hl, hc⟩ := sfToNFA_spec e
  refine ⟨by simp [sfRegexToDFA, hl], ?_⟩
  change Fintype.card (nfaToDFA (sfToNFA e)).Q ≤ 2 ^ tower e.negDepth (2 * e.size); rw [card_nfaToDFA]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) hc

/-!
## Section 5: Concrete Verified Witnesses and Negation-Depth Sharpness
-/
/-- Exact symbol-length recurrence for `yardstickStr K m k hk`. -/
def yardstickExactLen (m : ℕ) : ℕ → ℕ
  | 0 => 3 * m + 1
  | k + 1 => tower (k + 1) m * (yardstickExactLen m k + 3) + 1
/-- Kernel-checked power-tower and exact yardstick-length evaluations for `k = 0, 1, 2, 3` at `m = 2`. -/
theorem sm73_tower_and_yardstick_witnesses_0123 : tower 0 2 = 2 ∧ tower 1 2 = 4 ∧ tower 2 2 = 16 ∧ tower 3 2 = 65536 ∧
    yardstickExactLen 2 0 = 7 ∧ yardstickExactLen 2 1 = 41 ∧
    yardstickExactLen 2 2 = 705 ∧ yardstickExactLen 2 3 = 46399489 ∧
    (yardstickStr 1 2 0 (by decide)).length = 7 ∧
    (yardstickStr 2 2 1 (by decide)).length = 41 := by decide
/-- First symbol of `frame K m k hk leaf` is always `.mark ⟨k, hk⟩`. -/
theorem frame_head_eq_mark {K m k : ℕ} (hk : k < K) (leaf : Fin (tower k m) → List (SM73Alpha K)) :
    ∃ rest, frame K m k hk leaf = .mark ⟨k, hk⟩ :: rest := by
  cases k <;> exact ⟨_, rfl⟩
/-- Exact boolean characterization of `sfMatches (nonYardstickRegex K m k hk) w` for all `K, m ≥ 1, k` and concrete
  evaluation checks at `k = 0, 1, 2` (`m = 2`, `tower k 2 = 2, 4, 16`). -/
theorem sm73_yardstick_matches_witnesses_012 : (∀ {K m k : ℕ} (hk : k < K), 1 ≤ m → ∀ w : List (SM73Alpha K),
      sfMatches (nonYardstickRegex K m k hk) w = decide (w ≠ yardstickStr K m k hk)) ∧
    sfMatches (nonYardstickRegex 1 2 0 (by decide)) (yardstickStr 1 2 0 (by decide)) = false ∧
    sfMatches (nonYardstickRegex 2 2 1 (by decide)) (yardstickStr 2 2 1 (by decide)) = false ∧
    sfMatches (nonYardstickRegex 3 2 2 (by decide)) (yardstickStr 3 2 2 (by decide)) = false ∧
    sfMatches (nonYardstickRegex 1 2 0 (by decide)) [] = true ∧
    sfMatches (nonYardstickRegex 1 2 0 (by decide)) (.b0 :: yardstickStr 1 2 0 (by decide)) = true ∧
    sfMatches (nonYardstickRegex 2 2 1 (by decide)) (.b0 :: yardstickStr 2 2 1 (by decide)) = true ∧
    sfMatches (nonYardstickRegex 3 2 2 (by decide)) (.b0 :: yardstickStr 3 2 2 (by decide)) = true := by
  have hchar : ∀ {K m k : ℕ} (hk : k < K), 1 ≤ m → ∀ w : List (SM73Alpha K),
      sfMatches (nonYardstickRegex K m k hk) w = decide (w ≠ yardstickStr K m k hk) := by
    intro K m k hk hm w; have hiff := not_mem_nonYardstickRegex_iff hk hm w
    by_cases hw : w = yardstickStr K m k hk
    · subst hw; have hnot : yardstickStr K m k hk ∉ (nonYardstickRegex K m k hk).lang := hiff.mpr rfl
      simp [Bool.eq_false_iff.mpr fun ht => hnot ((sfMatches_iff _ _).mp ht)]
    · have hin : w ∈ (nonYardstickRegex K m k hk).lang :=
        Classical.not_not.mp (mt hiff.mp hw)
      simp [hw, (sfMatches_iff _ _).mpr hin]
  have hne_b0 : ∀ {K m k : ℕ} (hk : k < K),
      SM73Alpha.b0 :: yardstickStr K m k hk ≠ yardstickStr K m k hk := by
    intro K m k hk heq; obtain ⟨rest, hy⟩ := frame_head_eq_mark hk (fun _ => pairBits (false, false))
    change yardstickStr K m k hk = _ at hy
    conv_rhs at heq => rw [hy]
    injection heq with h0; exact nomatch h0
  refine ⟨hchar, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hchar (by decide) (by decide)]; simp
  · rw [hchar (by decide) (by decide)]; simp
  · rw [hchar (by decide) (by decide)]; simp
  · rw [hchar (by decide) (by decide)]; decide
  · rw [hchar (by decide) (by decide)]; exact decide_eq_true (hne_b0 _)
  · rw [hchar (by decide) (by decide)]; exact decide_eq_true (hne_b0 _)
  · rw [hchar (by decide) (by decide)]; exact decide_eq_true (hne_b0 _)
/-- Concrete satisfiable 2-variable 3-CNF instance `(x₀ ∨ x₁ ∨ x₁) ∧ (¬x₀ ∨ ¬x₁ ∨ ¬x₁)` (`α = [true, false]`) and
  unsatisfiable 1-variable 3-CNF instance `(x₀) ∧ (¬x₀)` verified on `cnf3ToFinRegex` by kernel `decide`! -/
def witnessSatCNF : List (Clause3 2) :=
  [((⟨0, by decide⟩, true), (⟨1, by decide⟩, true), (⟨1, by decide⟩, true)),
   ((⟨0, by decide⟩, false), (⟨1, by decide⟩, false), (⟨1, by decide⟩, false))]
/-- Concrete unsatisfiable 1-variable 3-CNF witness `(x₀) ∧ (¬x₀)`. -/
def witnessUnsatCNF : List (Clause3 1) :=
  [((⟨0, by decide⟩, true), (⟨0, by decide⟩, true), (⟨0, by decide⟩, true)),
   ((⟨0, by decide⟩, false), (⟨0, by decide⟩, false), (⟨0, by decide⟩, false))]
/-- Kernel-verified satisfiable and unsatisfiable 3-CNF to `FinRegex` gadget witnesses. -/
theorem sm73_cnf3_finRegex_gadget_witnesses : finMatches (cnf3ToFinRegex 2 witnessSatCNF) [true, false] = false ∧
    finMatches (cnf3ToFinRegex 2 witnessSatCNF) [false, false] = true ∧
    finMatches (cnf3ToFinRegex 2 witnessSatCNF) [true, true] = true ∧
    CNF3Sat 2 witnessSatCNF ∧
    (cnf3ToFinRegex 2 witnessSatCNF).lang ≠ (anyBitPow 2).lang ∧
    finMatches (cnf3ToFinRegex 1 witnessUnsatCNF) [false] = true ∧
    finMatches (cnf3ToFinRegex 1 witnessUnsatCNF) [true] = true ∧
    ¬ CNF3Sat 1 witnessUnsatCNF ∧
    (cnf3ToFinRegex 1 witnessUnsatCNF).lang = (anyBitPow 1).lang := by
  have h1 : finMatches (cnf3ToFinRegex 2 witnessSatCNF) [true, false] = false := by decide
  have h2 : finMatches (cnf3ToFinRegex 2 witnessSatCNF) [false, false] = true := by decide
  have h3 : finMatches (cnf3ToFinRegex 2 witnessSatCNF) [true, true] = true := by decide
  have h4 : finMatches (cnf3ToFinRegex 1 witnessUnsatCNF) [false] = true := by decide
  have h5 : finMatches (cnf3ToFinRegex 1 witnessUnsatCNF) [true] = true := by decide
  obtain ⟨_, _, hsat_iff, hwit_sat⟩ := sm73_finite_regex_inequiv_np_complete 2 witnessSatCNF
  have hneq : (cnf3ToFinRegex 2 witnessSatCNF).lang ≠ (anyBitPow 2).lang :=
    hwit_sat.mpr ⟨[true, false], rfl, h1⟩
  obtain ⟨_, _, hunsat_iff, hwit_unsat⟩ := sm73_finite_regex_inequiv_np_complete 1 witnessUnsatCNF
  have heq : (cnf3ToFinRegex 1 witnessUnsatCNF).lang = (anyBitPow 1).lang := by
    by_contra hne1; obtain ⟨w, hlen, hm⟩ := hwit_unsat.mp hne1
    rcases w with _ | ⟨b, _ | _⟩
    · simp at hlen
    · cases b
      · rw [h4] at hm; exact nomatch hm
      · rw [h5] at hm; exact nomatch hm
    · simp at hlen
  exact ⟨h1, h2, h3, hsat_iff.mpr hneq, hneq, h4, h5, fun hs => (hunsat_iff.mp hs) heq, heq⟩

/-!
## Section 3A: Structural Polish Emission Programs (`EmitProg`)
-/
/-- Polish encoding of `liftExact K e` over `FiveSym`. -/
def encK (K : ℕ) (e : SFRegex (SM73Alpha K)) : List Bool := encodeSFRegex (liftExact K e)
/-- Prefix bitstring emitted before `encK K e` in `encK K (.compl e)`. -/
def complPre (K : ℕ) : List Bool := [true, false, true, false, true, true, true, false, true, true, false, true] ++
    encodeSFRegex (badMarkerRegex K) ++ [true, false, true, true, false, true]
@[simp] private theorem encK_empty (K : ℕ) : encK K .empty = [false, false, false] := rfl
@[simp] private theorem encK_epsilon (K : ℕ) : encK K .epsilon = [false, false, true] := rfl
@[simp] private theorem encK_union (K : ℕ) (a b : SFRegex (SM73Alpha K)) :
    encK K (.union a b) = [false, true, true] ++ encK K a ++ encK K b := rfl
@[simp] private theorem encK_concat (K : ℕ) (a b : SFRegex (SM73Alpha K)) :
    encK K (.concat a b) = [true, false, false] ++ encK K a ++ encK K b := rfl
@[simp] private theorem encK_compl (K : ℕ) (a : SFRegex (SM73Alpha K)) :
    encK K (.compl a) = complPre K ++ encK K a := by
  simp [encK, liftExact, SFRegex.sfInter, encodeSFRegex, complPre, List.append_assoc]
@[simp] private theorem encK_sfInter (K : ℕ) (a b : SFRegex (SM73Alpha K)) : encK K (a.sfInter b) =
      complPre K ++ ([false, true, true] ++ (complPre K ++ encK K a) ++ (complPre K ++ encK K b)) := by
  simp [SFRegex.sfInter, List.append_assoc]
private theorem encK_pow (K : ℕ) (r : SFRegex (SM73Alpha K)) : ∀ n : ℕ, encK K (r.pow n) =
      (List.replicate n ([true, false, false] ++ encK K r)).flatten ++ [false, false, true]
  | 0 => rfl
  | n + 1 => by
    simp only [SFRegex.pow, encK_concat, encK_pow K r n, List.replicate_succ, List.flatten_cons, List.append_assoc]
private theorem encK_unionList_cons_nonempty (K : ℕ) (e : SFRegex (SM73Alpha K))
    {es : List (SFRegex (SM73Alpha K))} (hne : es ≠ []) :
    encK K (SFRegex.unionList (e :: es)) =
      [false, true, true] ++ encK K e ++ encK K (SFRegex.unionList es) := by
  cases es with
  | nil => exact absurd rfl hne
  | cons _ _ => rfl
private theorem encK_unionList_append_nonempty (K : ℕ) (as : List (SFRegex (SM73Alpha K)))
    {bs : List (SFRegex (SM73Alpha K))} (hne : bs ≠ []) :
    encK K (SFRegex.unionList (as ++ bs)) =
      (as.flatMap fun e => [false, true, true] ++ encK K e) ++ encK K (SFRegex.unionList bs) := by
  induction as with
  | nil => simp
  | cons a as ih =>
    have hne' : as ++ bs ≠ [] := by intro h; exact hne (List.append_eq_nil_iff.mp h).2
    rw [List.cons_append, encK_unionList_cons_nonempty K a hne', ih]; simp [List.append_assoc]
/-- Interleaving a separator list `sep` between consecutive chunks in `cs`. -/
def interleaveWith {α : Type*} (sep : List α) : List (List α) → List α
  | [] => []
  | [c] => c
  | c :: cs => c ++ sep ++ interleaveWith sep cs
/-- Inner body operations allowed inside an outer `m`-cell loop (`0 ≤ i < x.length`). -/
inductive EmitOpInner : Type where
  | lit : List Bool → EmitOpInner
  | repeatBefore : List Bool → EmitOpInner
  | repeatAfter : List Bool → EmitOpInner
  | fixedChunk : ℕ → EmitOpInner
/-- Pure emission program before the trailing `stepChunks` interleaving pass. -/
inductive EmitProg : Type where
  | nop : EmitProg
  | seq : EmitProg → EmitProg → EmitProg
  | lit : List Bool → EmitProg
  | repeatAll : List Bool → EmitProg
  | fixedChunk : ℕ → EmitProg
  | loopM : (Bool → Bool → Bool → List EmitOpInner) → EmitProg
/-- Mathematical semantics of `EmitOpInner` at outer cursor `i < x.length`. -/
def EmitOpInner.eval (chunks : List (List Bool)) (m i : ℕ) : EmitOpInner → List Bool
  | .lit bs => bs
  | .repeatBefore bs => (List.replicate i bs).flatten
  | .repeatAfter bs => (List.replicate (m - 1 - i) bs).flatten
  | .fixedChunk idx => chunks.getD idx []
/-- Mathematical semantics of `EmitProg` on input bitstring `x` with chunk table `chunks`. -/
def EmitProg.eval (chunks : List (List Bool)) (x : List Bool) : EmitProg → List Bool
  | .nop => []
  | .seq p₁ p₂ => p₁.eval chunks x ++ p₂.eval chunks x
  | .lit bs => bs
  | .repeatAll bs => (List.replicate x.length bs).flatten
  | .fixedChunk idx => chunks.getD idx []
  | .loopM body =>
      ((List.finRange x.length).map fun i =>
        ((body (i.val == 0) (i.val + 1 == x.length) x[i.val]).map
          (EmitOpInner.eval chunks x.length i.val)).flatten).flatten
/-- Predicate stating that an `EmitProg` uses neither `fixedChunk` nor the input bit `x[i]`. -/
def EmitProg.PureCount : EmitProg → Prop
  | .nop | .lit _ | .repeatAll _ => True
  | .fixedChunk _ => False
  | .seq p₁ p₂ => p₁.PureCount ∧ p₂.PureCount
  | .loopM body =>
      ∀ f l : Bool, body f l false = body f l true ∧
        ∀ op ∈ body f l false, ∀ idx, op ≠ .fixedChunk idx
/-- Homomorphic `EmitProg` combinators mirroring `SFRegex` constructors. -/
def epConst (K : ℕ) (e : SFRegex (SM73Alpha K)) : EmitProg := .lit (encK K e)
/-- Specification and properties of `epUnion`. -/
def epUnion (p₁ p₂ : EmitProg) : EmitProg := .seq (.lit [false, true, true]) (.seq p₁ p₂)
/-- Specification and properties of `epConcat`. -/
def epConcat (p₁ p₂ : EmitProg) : EmitProg := .seq (.lit [true, false, false]) (.seq p₁ p₂)
/-- Specification and properties of `epCompl`. -/
def epCompl (K : ℕ) (p : EmitProg) : EmitProg := .seq (.lit (complPre K)) p
/-- Specification and properties of `epInter`. -/
def epInter (K : ℕ) (p₁ p₂ : EmitProg) : EmitProg := epCompl K (epUnion (epCompl K p₁) (epCompl K p₂))
/-- Specification and properties of `epUnionList`. -/
def epUnionList : List EmitProg → EmitProg
  | [] => .lit [false, false, false]
  | [p] => p
  | p :: ps => epUnion p (epUnionList ps)
/-- Specification and properties of `epPowM`. -/
def epPowM (K : ℕ) (r : SFRegex (SM73Alpha K)) : EmitProg :=
  .seq (.repeatAll ([true, false, false] ++ encK K r)) (.lit [false, false, true])
@[simp] private theorem epConst_eval (chunks : List (List Bool)) (x : List Bool) (K : ℕ)
    (e : SFRegex (SM73Alpha K)) : (epConst K e).eval chunks x = encK K e := rfl
@[simp] private theorem epUnion_eval (chunks : List (List Bool)) (x : List Bool) (p₁ p₂ : EmitProg) :
    (epUnion p₁ p₂).eval chunks x =
      [false, true, true] ++ p₁.eval chunks x ++ p₂.eval chunks x := by
  simp [epUnion, EmitProg.eval]
@[simp] private theorem epConcat_eval (chunks : List (List Bool)) (x : List Bool) (p₁ p₂ : EmitProg) :
    (epConcat p₁ p₂).eval chunks x =
      [true, false, false] ++ p₁.eval chunks x ++ p₂.eval chunks x := by
  simp [epConcat, EmitProg.eval]
@[simp] private theorem epCompl_eval (chunks : List (List Bool)) (x : List Bool) (K : ℕ) (p : EmitProg) :
    (epCompl K p).eval chunks x = complPre K ++ p.eval chunks x := rfl
@[simp] private theorem epInter_eval (chunks : List (List Bool)) (x : List Bool) (K : ℕ) (p₁ p₂ : EmitProg) :
    (epInter K p₁ p₂).eval chunks x =
      complPre K ++ ([false, true, true] ++ (complPre K ++ p₁.eval chunks x) ++
        (complPre K ++ p₂.eval chunks x)) := by
  simp [epInter, List.append_assoc]
@[simp] private theorem epPowM_eval (chunks : List (List Bool)) (x : List Bool) (K : ℕ) (r : SFRegex (SM73Alpha K)) :
    (epPowM K r).eval chunks x = encK K (r.pow x.length) := by
  simp [epPowM, EmitProg.eval, encK_pow]
private theorem epUnionList_eval (chunks : List (List Bool)) (x : List Bool) (K : ℕ) :
    ∀ (pes : List (EmitProg × SFRegex (SM73Alpha K))),
      (∀ pe ∈ pes, pe.1.eval chunks x = encK K pe.2) →
      (epUnionList (pes.map Prod.fst)).eval chunks x = encK K (SFRegex.unionList (pes.map Prod.snd))
  | [], _ => rfl
  | [pe], h => h pe List.mem_cons_self
  | pe₁ :: pe₂ :: pes, h => by
    have h1 := h pe₁ List.mem_cons_self
    have hrest := epUnionList_eval chunks x K (pe₂ :: pes) (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons] at hrest ⊢
    simp only [epUnionList, SFRegex.unionList, epUnion_eval, encK_union, h1, hrest]
private theorem epUnionList_pureCount : ∀ {ps : List EmitProg}, (∀ p ∈ ps, p.PureCount) → (epUnionList ps).PureCount
  | [], _ => trivial
  | [p], h => h p List.mem_cons_self
  | p₁ :: _p₂ :: _ps, h =>
      ⟨trivial, h p₁ List.mem_cons_self,
        epUnionList_pureCount fun q hq => h q (List.mem_cons_of_mem _ hq)⟩
/-- Inner-loop helper combinators mirroring `concat`, `pow i`, and `pow (m - 1 - i)`. -/
def inConst (K : ℕ) (e : SFRegex (SM73Alpha K)) : List EmitOpInner := [.lit (encK K e)]
/-- Specification and properties of `inConcat`. -/
def inConcat (a b : List EmitOpInner) : List EmitOpInner := .lit [true, false, false] :: (a ++ b)
/-- Specification and properties of `inPowBefore`. -/
def inPowBefore (K : ℕ) (r : SFRegex (SM73Alpha K)) : List EmitOpInner :=
  [.repeatBefore ([true, false, false] ++ encK K r), .lit [false, false, true]]
/-- Specification and properties of `inPowAfter`. -/
def inPowAfter (K : ℕ) (r : SFRegex (SM73Alpha K)) : List EmitOpInner :=
  [.repeatAfter ([true, false, false] ++ encK K r), .lit [false, false, true]]
private theorem evalInnerList_append (chunks : List (List Bool)) (m i : ℕ) (a b : List EmitOpInner) :
    ((a ++ b).map (EmitOpInner.eval chunks m i)).flatten =
      (a.map (EmitOpInner.eval chunks m i)).flatten ++
        (b.map (EmitOpInner.eval chunks m i)).flatten := by
  simp [List.map_append, List.flatten_append]
@[simp] private theorem inConst_eval (chunks : List (List Bool)) (m i K : ℕ) (e : SFRegex (SM73Alpha K)) :
    ((inConst K e).map (EmitOpInner.eval chunks m i)).flatten = encK K e := by
  simp [inConst, EmitOpInner.eval]
@[simp] private theorem inConcat_eval (chunks : List (List Bool)) (m i : ℕ) (a b : List EmitOpInner) :
    ((inConcat a b).map (EmitOpInner.eval chunks m i)).flatten =
      [true, false, false] ++ (a.map (EmitOpInner.eval chunks m i)).flatten ++
        (b.map (EmitOpInner.eval chunks m i)).flatten := by
  simp only [inConcat, List.map_cons, List.flatten_cons, EmitOpInner.eval, evalInnerList_append, List.append_assoc]
@[simp] private theorem inPowBefore_eval (chunks : List (List Bool)) (m i K : ℕ) (r : SFRegex (SM73Alpha K)) :
    ((inPowBefore K r).map (EmitOpInner.eval chunks m i)).flatten = encK K (r.pow i) := by
  simp [inPowBefore, EmitOpInner.eval, encK_pow]
@[simp] private theorem inPowAfter_eval (chunks : List (List Bool)) (m i K : ℕ) (r : SFRegex (SM73Alpha K)) :
    ((inPowAfter K r).map (EmitOpInner.eval chunks m i)).flatten = encK K (r.pow (m - 1 - i)) := by
  simp [inPowAfter, EmitOpInner.eval, encK_pow]
/-- Generic 4-term per-index `unionList` lemma for `diffBase` and `bfIncZeroList` (`1 ≤ m`). -/
theorem loopM_four_terms_eval (chunks : List (List Bool)) (x : List Bool) (hx : 1 ≤ x.length)
    (K : ℕ) (t0 t1 t2 t3 : Fin x.length → SFRegex (SM73Alpha K))
    (o0 o1 o2 o3 : List EmitOpInner)
    (ho0 : ∀ i : Fin x.length, (o0.map (EmitOpInner.eval chunks x.length i.val)).flatten = encK K (t0 i))
    (ho1 : ∀ i : Fin x.length, (o1.map (EmitOpInner.eval chunks x.length i.val)).flatten = encK K (t1 i))
    (ho2 : ∀ i : Fin x.length, (o2.map (EmitOpInner.eval chunks x.length i.val)).flatten = encK K (t2 i))
    (ho3 : ∀ i : Fin x.length, (o3.map (EmitOpInner.eval chunks x.length i.val)).flatten = encK K (t3 i)) :
    (EmitProg.loopM fun _ isLast _ =>
      [EmitOpInner.lit [false, true, true]] ++ o0 ++ [EmitOpInner.lit [false, true, true]] ++ o1 ++
      [EmitOpInner.lit [false, true, true]] ++ o2 ++
      (if isLast then [] else [EmitOpInner.lit [false, true, true]]) ++ o3).eval chunks x =
      encK K (SFRegex.unionList ((List.finRange x.length).flatMap fun i =>
        [t0 i, t1 i, t2 i, t3 i])) := by
  let f : Fin x.length → List (SFRegex (SM73Alpha K)) := fun i => [t0 i, t1 i, t2 i, t3 i]
  let g : Fin x.length → List Bool := fun i =>
    (([EmitOpInner.lit [false, true, true]] ++ o0 ++ [EmitOpInner.lit [false, true, true]] ++ o1 ++
      [EmitOpInner.lit [false, true, true]] ++ o2 ++
      (if (i.val + 1 == x.length) = true then [] else [EmitOpInner.lit [false, true, true]]) ++ o3).map
      (EmitOpInner.eval chunks x.length i.val)).flatten
  dsimp only [EmitProg.eval]
  change ((List.finRange x.length).map g).flatten =
    encK K (SFRegex.unionList ((List.finRange x.length).flatMap f))
  have hgen : ∀ (is : List (Fin x.length)), is ≠ [] →
      (∀ idx : Fin is.length, (is[idx].val + 1 == x.length) = decide (idx.val + 1 = is.length)) →
      (is.map g).flatten = encK K (SFRegex.unionList (is.flatMap f)) := by
    intro is
    induction is with
    | nil => intro hne; exact absurd rfl hne
    | cons i rest ih =>
      intro _ hlast
      cases rest with
      | nil =>
        have hl0 : (i.val + 1 == x.length) = true := by simpa using hlast ⟨0, by simp⟩
        simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
          List.flatMap_cons, List.flatMap_nil, g, f, hl0, ↓reduceIte]
        simp only [evalInnerList_append, List.map_cons, List.map_nil, List.flatten_cons,
          List.flatten_nil, EmitOpInner.eval, ho0 i, ho1 i, ho2 i, ho3 i,
          SFRegex.unionList, encK_union, List.append_nil, List.append_assoc]
      | cons i2 rest' =>
        have hl0 : (i.val + 1 == x.length) = false := by simpa using hlast ⟨0, by simp⟩
        have hne_f : (i2 :: rest').flatMap f ≠ [] := by simp [f]
        rw [List.flatMap_cons, encK_unionList_append_nonempty K (f i) hne_f, List.map_cons,
          List.flatten_cons, ih (List.cons_ne_nil _ _) (fun idx => by
            simpa [List.getElem_cons_succ] using hlast ⟨idx.val + 1, by simp⟩)]
        congr 1
        simp only [g, f, hl0, Bool.false_eq_true, ↓reduceIte, evalInnerList_append,
          List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, EmitOpInner.eval,
          ho0 i, ho1 i, ho2 i, ho3 i, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.append_assoc]
  exact hgen (List.finRange x.length)
    (by intro h; have := congrArg List.length h; rw [List.length_finRange, List.length_nil] at this; omega)
    (fun idx => by simp [List.getElem_finRange, BEq.beq])
/-- Inner ops for a single `diffBaseTerm K m hk p pos b`. -/
def diffBaseTermOps (K : ℕ) (hk : 0 < K) (pos : Fin 2) (b : Bool) : List EmitOpInner :=
  let mark0 : SFRegex (SM73Alpha K) := .char (.mark ⟨0, hk⟩)
  let blk0 : SFRegex (SM73Alpha K) := .concat (bitsLen K 2) mark0
  inConcat (inConst K mark0) (inConcat (inPowBefore K blk0)
    (inConcat (inConst K (bitAt K 2 pos b)) (inConcat (inConst K mark0)
      (inConcat (inConst K (noMarkGe K 1)) (inConcat (inConst K (hasMarkGe K 1))
        (inConcat (inConst K (noMarkGe K 1)) (inConcat (inConst K mark0)
          (inConcat (inConst K (bitAt K 2 pos (!b)))
            (inConcat (inConst K mark0) (inPowAfter K blk0))))))))))
/-- Pure-count `EmitProg` for `diffBase K m hk`. -/
def emitDiffBaseProg (K : ℕ) (hk : 0 < K) : EmitProg :=
  let o0 := diffBaseTermOps K hk ⟨0, by decide⟩ false
  let o1 := diffBaseTermOps K hk ⟨0, by decide⟩ true
  let o2 := diffBaseTermOps K hk ⟨1, by decide⟩ false
  let o3 := diffBaseTermOps K hk ⟨1, by decide⟩ true
  .loopM fun _ isLast _ =>
    [.lit [false, true, true]] ++ o0 ++ [.lit [false, true, true]] ++ o1 ++
    [.lit [false, true, true]] ++ o2 ++
    (if isLast then [] else [.lit [false, true, true]]) ++ o3
private theorem emitDiffBaseProg_eval (chunks : List (List Bool)) (x : List Bool) (hx : 1 ≤ x.length)
    (K : ℕ) (hk : 0 < K) :
    (emitDiffBaseProg K hk).eval chunks x = encK K (diffBase K x.length hk) := by
  have hterm : ∀ (pos : Fin 2) (b : Bool) (i : Fin x.length),
      ((diffBaseTermOps K hk pos b).map (EmitOpInner.eval chunks x.length i.val)).flatten =
        encK K (diffBaseTerm K x.length hk i pos b) := by
    intro pos b i; simp [diffBaseTermOps, diffBaseTerm]
  dsimp only [emitDiffBaseProg, diffBase]
  rw [loopM_four_terms_eval chunks x hx K _ _ _ _ _ _ _ _
    (hterm ⟨0, by decide⟩ false) (hterm ⟨0, by decide⟩ true)
    (hterm ⟨1, by decide⟩ false) (hterm ⟨1, by decide⟩ true)]
  rfl
/-- Pure-count recursive `EmitProg` for `Diff K m k hk` and `Same K m k hk`. -/
def emitDiffProg (K : ℕ) : (k : ℕ) → k < K → EmitProg
  | 0, hk => emitDiffBaseProg K hk
  | k + 1, hk =>
      let markK1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k + 1, hk⟩)
      let sameK := epCompl K (emitDiffProg K k (Nat.lt_of_succ_lt hk))
      let sameSide := epConcat sameK (epConst K (bitsLen K 2))
      let diffSide := epConst K (SFRegex.unionList (diffSuccList K k hk))
      epConcat (epConst K (noMarkGe K (k + 2)))
        (epConcat (epConst K markK1)
          (epConcat (epInter K sameSide diffSide)
            (epConcat (epConst K markK1) (epConst K (noMarkGe K (k + 2))))))
/-- Specification and properties of `emitSameProg`. -/
def emitSameProg (K k : ℕ) (hk : k < K) : EmitProg := epCompl K (emitDiffProg K k hk)
private theorem emitDiffProg_eval (chunks : List (List Bool)) (x : List Bool) (hx : 1 ≤ x.length)
    (K : ℕ) : ∀ (k : ℕ) (hk : k < K),
      (emitDiffProg K k hk).eval chunks x = encK K (Diff K x.length k hk)
  | 0, hk => emitDiffBaseProg_eval chunks x hx K hk
  | k + 1, hk => by
      simp [emitDiffProg, Diff, emitDiffProg_eval chunks x hx K k (Nat.lt_of_succ_lt hk)]
private theorem emitSameProg_eval (chunks : List (List Bool)) (x : List Bool) (hx : 1 ≤ x.length)
    (K k : ℕ) (hk : k < K) :
    (emitSameProg K k hk).eval chunks x = encK K (Same K x.length k hk) := by
  simp [emitSameProg, Same, emitDiffProg_eval chunks x hx K k hk]
private theorem noFixedChunk_inConcat {a b : List EmitOpInner} (ha : ∀ op ∈ a, ∀ idx, op ≠ .fixedChunk idx)
    (hb : ∀ op ∈ b, ∀ idx, op ≠ .fixedChunk idx) :
    ∀ op ∈ inConcat a b, ∀ idx, op ≠ .fixedChunk idx := by
  intro op hop idx; simp only [inConcat, List.mem_cons, List.mem_append] at hop
  rcases hop with rfl | h1 | h2
  · simp
  · exact ha op h1 idx
  · exact hb op h2 idx
private theorem emitDiffProg_pureCount (K : ℕ) : ∀ (k : ℕ) (hk : k < K), (emitDiffProg K k hk).PureCount
  | 0, hk => by
      intro f l; refine ⟨rfl, ?_⟩
      have hterm : ∀ (pos : Fin 2) (b : Bool) op, op ∈ diffBaseTermOps K hk pos b →
          ∀ idx, op ≠ .fixedChunk idx := by
        intro pos b op hop idx; dsimp only [diffBaseTermOps, inConcat, inConst, inPowBefore, inPowAfter] at hop
        aesop
      intro op hop idx; simp only [List.mem_append] at hop
      aesop
  | k + 1, hk => by
      have ih := emitDiffProg_pureCount K k (Nat.lt_of_succ_lt hk)
      simp [emitDiffProg, epConcat, epInter, epUnion, epCompl, epConst, EmitProg.PureCount, ih]
/-- Specification and properties of `emitSameProg_pureCount`. -/
theorem emitSameProg_pureCount (K k : ℕ) (hk : k < K) : (emitSameProg K k hk).PureCount :=
  ⟨trivial, emitDiffProg_pureCount K k hk⟩
/-- Inner ops for `bfIncZeroTerm K m hk 2 q b c`. -/
def bfIncZeroTermOps (K : ℕ) (hk : 1 < K) (b c : Bool) : List EmitOpInner :=
  let mark1 : SFRegex (SM73Alpha K) := .char (.mark ⟨1, hk⟩)
  let mark0 : SFRegex (SM73Alpha K) := .char (.mark ⟨0, Nat.lt_of_succ_lt hk⟩)
  let blk0 : SFRegex (SM73Alpha K) := .concat (bitsLen K 2) mark0
  inConcat (inConst K .sigmaStar) (inConcat (inConst K mark1)
    (inConcat (inConst K mark0) (inConcat (inPowBefore K blk0)
      (inConcat (inConst K (pairRegex K b c)) (inConcat (inConst K mark0)
        (inConcat (inPowAfter K blk0) (inConcat (inConst K (bitsLen K 2))
          (inConcat (inConst K mark1) (inConcat (inConst K mark0)
            (inConcat (inPowBefore K blk0)
              (inConcat (inConst K (bitAt K 2 ⟨0, by decide⟩ (!(xor b c))))
                (inConcat (inConst K mark0) (inConst K .sigmaStar)))))))))))))
/-- `EmitProg` for `bfIncRegex K m k' hk 2`. -/
def emitBfInc2Prog (K : ℕ) : (k' : ℕ) → k' + 1 < K → EmitProg
  | 0, hk =>
      let o0 := bfIncZeroTermOps K hk false false; let o1 := bfIncZeroTermOps K hk false true
      let o2 := bfIncZeroTermOps K hk true false; let o3 := bfIncZeroTermOps K hk true true
      .loopM fun _ isLast _ =>
        [.lit [false, true, true]] ++ o0 ++ [.lit [false, true, true]] ++ o1 ++
        [.lit [false, true, true]] ++ o2 ++
        (if isLast then [] else [.lit [false, true, true]]) ++ o3
  | k'' + 1, hk =>
      let hk' : k'' + 1 < K := Nat.lt_of_succ_lt hk; let hk'' : k'' < K := Nat.lt_of_succ_lt hk'
      let markK1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k'' + 2, hk⟩)
      let markK : SFRegex (SM73Alpha K) := .char (.mark ⟨k'' + 1, hk'⟩)
      epConcat (epConst K .sigmaStar) (epConcat (epConst K markK1)
        (epConcat (epConst K (noMarkGe K (k'' + 2))) (epConcat (epConst K markK)
          (epConcat (epInter K (epConcat (emitSameProg K k'' hk'') (epConst K (bitsLen K 2)))
              (epConst K (SFRegex.unionList (bfIncSuccSideList K k'' hk))))
            (epConcat (epConst K markK)
              (epConcat (epConst K (noMarkGe K (k'' + 2)))
                (epConcat (epConst K markK1) (epConst K .sigmaStar))))))))
private theorem emitBfInc2Prog_eval (chunks : List (List Bool)) (x : List Bool) (hx : 1 ≤ x.length)
    (K : ℕ) : ∀ (k' : ℕ) (hk : k' + 1 < K) (wLeaf : ℕ),
      (k' = 0 → wLeaf = 2) →
      (emitBfInc2Prog K k' hk).eval chunks x = encK K (bfIncRegex K x.length k' hk wLeaf)
  | 0, hk, _, hw => by
      obtain rfl := hw rfl
      have hterm : ∀ (b c : Bool) (i : Fin x.length),
          ((bfIncZeroTermOps K hk b c).map (EmitOpInner.eval chunks x.length i.val)).flatten =
            encK K (bfIncZeroTerm K x.length hk 2 i b c) := by
        intro b c i; simp [bfIncZeroTermOps, bfIncZeroTerm]
      dsimp only [emitBfInc2Prog, bfIncRegex, bfIncZeroList]
      exact loopM_four_terms_eval chunks x hx K _ _ _ _ _ _ _ _
        (hterm false false) (hterm false true) (hterm true false) (hterm true true)
  | k'' + 1, hk, _, _ => by
      simp [emitBfInc2Prog, bfIncRegex,
        emitSameProg_eval chunks x hx K k'' (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk))]
/-- Parameterized 9-clause `badFrameClauses` builder in `EmitProg`. -/
def emitBadFrameClausesProg (K k' : ℕ) (hk : k' + 1 < K)
    (goodAddrProg goodPayProg bitsLeafProg incProg : EmitProg) : EmitProg :=
  let hk' : k' < K := Nat.lt_of_succ_lt hk; let markK1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, hk⟩)
  let markK : SFRegex (SM73Alpha K) := .char (.mark ⟨k', hk'⟩)
  let badSomeBlk := epConcat (epConst K .sigmaStar) (epConcat (epConst K markK1)
    (epConcat (epInter K (epConst K (noMarkGe K (k' + 1)))
        (epCompl K (epConcat goodAddrProg goodPayProg)))
      (epConcat (epConst K markK1) (epConst K .sigmaStar))))
  let badCarryZero : SFRegex (SM73Alpha K) := .concat .sigmaStar (.concat markK1 (.concat markK
    (.concat (noMarkGe K k') (.concat (bitAt K 2 ⟨1, by decide⟩ false) (.concat markK .sigmaStar)))))
  let badFirstZero : SFRegex (SM73Alpha K) := .concat markK1 (.concat (noMarkGe K (k' + 1))
    (.concat (bitAt K 2 ⟨0, by decide⟩ true) (.concat markK .sigmaStar)))
  let badLastMax : SFRegex (SM73Alpha K) := .concat .sigmaStar (.concat markK1
    (.concat (noMarkGe K (k' + 1)) (.concat (bitAt K 2 ⟨0, by decide⟩ false)
      (.concat markK (.concat (noMarkGe K (k' + 1)) markK1)))))
  let badNonLastMax := epConcat (epConst K .sigmaStar) (epConcat (epConst K (pairRegex K true true))
    (epConcat (epConst K markK) (epConcat bitsLeafProg
      (epConcat (epConst K markK1) (epConst K .sigmaPlus)))))
  epUnionList [epConst K (hasMarkGe K (k' + 2)),
    epConst K (.compl (.concat markK1 (.concat .sigmaStar markK1))),
    badSomeBlk, epConst K badCarryZero, epConst K (SFRegex.unionList (bfCarryStepList K k' hk)),
    epConst K badFirstZero, epConst K badLastMax, badNonLastMax, incProg]
private theorem emitBadFrameClausesProg_eval (chunks : List (List Bool)) (x : List Bool)
    (K k' : ℕ) (hk : k' + 1 < K) (wLeaf : ℕ)
    (badLeaf goodAddr : SFRegex (SM73Alpha K))
    (goodAddrProg goodPayProg bitsLeafProg incProg : EmitProg)
    (hA : goodAddrProg.eval chunks x = encK K goodAddr)
    (hP : goodPayProg.eval chunks x = encK K (SFRegex.sfInter (bitsLen K wLeaf) (.compl badLeaf)))
    (hB : bitsLeafProg.eval chunks x = encK K (bitsLen K wLeaf))
    (hI : incProg.eval chunks x = encK K (bfIncRegex K x.length k' hk wLeaf)) :
    (emitBadFrameClausesProg K k' hk goodAddrProg goodPayProg bitsLeafProg incProg).eval chunks x =
      encK K (SFRegex.unionList (badFrameClauses K x.length k' hk wLeaf badLeaf goodAddr)) := by
  simp only [emitBadFrameClausesProg, badFrameClauses, epUnionList, SFRegex.unionList,
    epUnion_eval, encK_union, epConcat_eval, encK_concat, epInter_eval, encK_sfInter,
    epCompl_eval, encK_compl, epConst_eval, hA, hP, hB, hI, List.append_assoc]
/-- Recursive `EmitProg` for `badFrameRegex K m k hk 2 .empty`. -/
def emitBadFrame2Prog (K : ℕ) : (k : ℕ) → k < K → EmitProg
  | 0, hk =>
      let mark0 : SFRegex (SM73Alpha K) := .char (.mark ⟨0, hk⟩)
      let blk0 : SFRegex (SM73Alpha K) := .concat (bitsLen K 2) mark0
      let badSomeLeaf : SFRegex (SM73Alpha K) := .concat .sigmaStar (.concat mark0
        (.concat (SFRegex.sfInter (bitsLen K 2) .empty) (.concat mark0 .sigmaStar)))
      epUnion (epCompl K (epConcat (epConst K mark0) (epPowM K blk0))) (epConst K badSomeLeaf)
  | k' + 1, hk =>
      emitBadFrameClausesProg K k' hk
        (epCompl K (emitBadFrame2Prog K k' (Nat.lt_of_succ_lt hk)))
        (epConst K (SFRegex.sfInter (bitsLen K 2) (.compl .empty)))
        (epConst K (bitsLen K 2))
        (emitBfInc2Prog K k' hk)
private theorem emitBadFrame2Prog_eval (chunks : List (List Bool)) (x : List Bool) (hx : 1 ≤ x.length)
    (K : ℕ) : ∀ (k : ℕ) (hk : k < K),
      (emitBadFrame2Prog K k hk).eval chunks x = encK K (badFrameRegex K x.length k hk 2 .empty)
  | 0, hk => by simp [emitBadFrame2Prog, badFrameRegex, badFrameBase]
  | k' + 1, hk => by
      dsimp only [emitBadFrame2Prog, badFrameRegex]
      exact emitBadFrameClausesProg_eval chunks x K k' hk 2 .empty _ _ _ _ _
        (by simp [emitBadFrame2Prog_eval chunks x hx K k' (Nat.lt_of_succ_lt hk)])
        rfl rfl (emitBfInc2Prog_eval chunks x hx K k' hk 2 (fun _ => rfl))
/-- Interior `(rL, sides)` list matching `[int0, int1, int3] ++ int2` in `compStepSuccClauses`. -/
def compIntPairs (M₀ : SM73TM) (k' : ℕ) : List (SFRegex (SM73Alpha (k' + 3)) × List (SFRegex (SM73Alpha (k' + 3)))) :=
  let K := k' + 3; let bl := bitsLen K (wCell M₀)
  let p0 := (noHeadRegex M₀ K, SM73TapeSym.all.map fun g =>
    compSide k' (cellRegex M₀ K (none, g)) (noHeadRegex M₀ K) (notCellRegex M₀ K (none, g)))
  let p1 := (bl, (List.finRange M₀.numStates).flatMap fun q => SM73TapeSym.all.map fun g =>
    compSide k' (cellRegex M₀ K (some q, g)) bl (notCellRegex M₀ K (midHeadNext M₀ false false q g)))
  let p3 := (bl, (List.finRange M₀.numStates).flatMap fun qR =>
    SM73TapeSym.all.flatMap fun gR => SM73TapeSym.all.map fun g =>
      compSide k' (cellRegex M₀ K (none, g)) (cellRegex M₀ K (some qR, gR))
        (notCellRegex M₀ K (fromRightNext M₀ qR gR g)))
  let p2s := (List.finRange M₀.numStates).flatMap fun qL => SM73TapeSym.all.map fun gL =>
    (cellRegex M₀ K (some qL, gL), SM73TapeSym.all.map fun g =>
      compSide k' (cellRegex M₀ K (none, g)) bl (notCellRegex M₀ K (fromLeftNext M₀ qL gL g)))
  [p0, p1, p3] ++ p2s
/-- Boundary clause list `leftC ++ rightC` of `compStepSuccClauses M₀ m k'` (`m`-independent). -/
def compBoundaryClauses (M₀ : SM73TM) (k' : ℕ) : List (SFRegex (SM73Alpha (k' + 3))) :=
  let K := k' + 3; let bl := bitsLen K (wCell M₀)
  let leftC := (SM73TapeSym.all.map fun g =>
      compLeftWrap k' (cellRegex M₀ K (none, g)) (noHeadRegex M₀ K) (notCellRegex M₀ K (none, g))) ++
    ((List.finRange M₀.numStates).flatMap fun q => SM73TapeSym.all.map fun g =>
      compLeftWrap k' (cellRegex M₀ K (some q, g)) bl (notCellRegex M₀ K (midHeadNext M₀ true false q g))) ++
    ((List.finRange M₀.numStates).flatMap fun qR => SM73TapeSym.all.flatMap fun gR => SM73TapeSym.all.map fun g =>
      compLeftWrap k' (cellRegex M₀ K (none, g)) (cellRegex M₀ K (some qR, gR))
        (notCellRegex M₀ K (fromRightNext M₀ qR gR g)))
  let rightC := (SM73TapeSym.all.map fun g =>
      compRightWrap k' (noHeadRegex M₀ K) (cellRegex M₀ K (none, g)) (notCellRegex M₀ K (none, g))) ++
    ((List.finRange M₀.numStates).flatMap fun q => SM73TapeSym.all.map fun g =>
      compRightWrap k' bl (cellRegex M₀ K (some q, g)) (notCellRegex M₀ K (midHeadNext M₀ false true q g))) ++
    ((List.finRange M₀.numStates).flatMap fun qL => SM73TapeSym.all.flatMap fun gL => SM73TapeSym.all.map fun g =>
      compRightWrap k' (cellRegex M₀ K (some qL, gL)) (cellRegex M₀ K (none, g))
        (notCellRegex M₀ K (fromLeftNext M₀ qL gL g)))
  leftC ++ rightC
private theorem compStepSuccClauses_eq_boundary_append_int (M₀ : SM73TM) (m k' : ℕ) : compStepSuccClauses M₀ m k' =
      compBoundaryClauses M₀ k' ++ (compIntPairs M₀ k').map (fun p => compIntWrap M₀ m k' p.1 p.2) := by
  simp [compStepSuccClauses, compBoundaryClauses, compIntPairs, List.map_flatMap, List.map_map,
    Function.comp_def, List.append_assoc]
/-- Prefix and suffix of `encK (k' + 3) (compIntWrap M₀ m k' rL sides)` surrounding `Same`. -/
def intWrapPre (k' : ℕ) (rL : SFRegex (SM73Alpha (k' + 3))) : List Bool :=
  let K := k' + 3; let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, by omega⟩)
  let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, by omega⟩)
  let nmk := noMarkGe K (k' + 1); let nm1 := noMarkGe K (k' + 2)
  [true, false, false] ++ encK K .sigmaStar ++ [true, false, false] ++ encK K mk1 ++
    [true, false, false] ++ encK K nm1 ++ [true, false, false] ++ encK K mkk ++
    [true, false, false] ++ encK K nmk ++ [true, false, false] ++ encK K rL ++
    [true, false, false] ++ encK K mkk ++ [true, false, false] ++
    complPre K ++ [false, true, true] ++ complPre K ++ [true, false, false]
/-- Specification and properties of `intWrapPost`. -/
def intWrapPost (M₀ : SM73TM) (k' : ℕ) (sides : List (SFRegex (SM73Alpha (k' + 3)))) : List Bool :=
  let K := k' + 3; let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, by omega⟩)
  let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, by omega⟩)
  let nm1 := noMarkGe K (k' + 2)
  encK K (bitsLen K (wCell M₀)) ++ complPre K ++ encK K (SFRegex.unionList sides) ++
    encK K (mkk.concat (nm1.concat (mk1.concat .sigmaStar)))
private theorem encK_compIntWrap_split (M₀ : SM73TM) (m k' : ℕ)
    (rL : SFRegex (SM73Alpha (k' + 3))) (sides : List (SFRegex (SM73Alpha (k' + 3)))) :
    encK (k' + 3) (compIntWrap M₀ m k' rL sides) =
      intWrapPre k' rL ++ encK (k' + 3) (Same (k' + 3) m k' (by omega)) ++
        intWrapPost M₀ k' sides := by
  simp [compIntWrap, intWrapPre, intWrapPost, List.append_assoc]
/-- Assemble interleaved chunk list from `(pre_r, post_r)` pairs. -/
def buildInterleavedChunks (acc : List Bool) : List (List Bool × List Bool) → List (List Bool)
  | [] => [acc]
  | [(a, b)] => [acc ++ a, b]
  | (a, b) :: rest => (acc ++ [false, true, true] ++ a) :: buildInterleavedChunks b rest
private theorem interleaveWith_buildInterleavedChunks (K : ℕ) (S : List Bool) :
    ∀ (pes : List ((List Bool × List Bool) × SFRegex (SM73Alpha K))) (acc : List Bool),
      pes ≠ [] →
      (∀ pe ∈ pes, pe.1.1 ++ S ++ pe.1.2 = encK K pe.2) →
      interleaveWith S (buildInterleavedChunks acc (pes.map Prod.fst)) =
        acc ++ encK K (SFRegex.unionList (pes.map Prod.snd))
  | [], _, hne, _ => absurd rfl hne
  | [((a, b), e)], acc, _, h => by
      have h0 := h ((a, b), e) List.mem_cons_self
      simp only [List.map_cons, List.map_nil, buildInterleavedChunks, interleaveWith, SFRegex.unionList]
      rw [List.append_assoc, List.append_assoc, ← List.append_assoc a S b, h0]
  | ((a, b), e₁) :: pe₂ :: pes, acc, _, h => by
      have h0 := h ((a, b), e₁) List.mem_cons_self; dsimp at h0
      have hrec := interleaveWith_buildInterleavedChunks K S (pe₂ :: pes) b
        (List.cons_ne_nil _ _) (fun q hq => h q (List.mem_cons_of_mem _ hq))
      simp only [List.map_cons] at hrec ⊢
      have hne_c : buildInterleavedChunks b (pe₂.1 :: pes.map Prod.fst) ≠ [] := by
        cases pes <;> simp [buildInterleavedChunks]
      cases hbc : buildInterleavedChunks b (pe₂.1 :: pes.map Prod.fst) with
      | nil => exact absurd hbc hne_c
      | cons c cs =>
        rw [hbc] at hrec; simp only [buildInterleavedChunks, hbc, interleaveWith, SFRegex.unionList, encK_union, hrec]
        rw [← h0]; simp [List.append_assoc]
/-- Complete `M₀`-dependent chunk table `diagChunks M₀ k'` (independent of `x` and `m`). -/
def diagChunks (M₀ : SM73TM) (k' : ℕ) : List (List Bool) := let K := k' + 3
  let c0 := encK K (SFRegex.sfInter (bitsLen K (wCell M₀)) (.compl (badCellRegex M₀ K)))
  let c1 := encK K (bitsLen K (wCell M₀)); let c2 := encK K (compLastRowClause M₀ k')
  let c3 := encK K (notCellRegex M₀ K (none, .blank)); let c4 := encK K (notCellRegex M₀ K (some M₀.qStart, .b0))
  let c5 := encK K (notCellRegex M₀ K (some M₀.qStart, .b1)); let c6 := encK K (notCellRegex M₀ K (none, .b0))
  let c7 := encK K (notCellRegex M₀ K (none, .b1))
  let bndPre := (compBoundaryClauses M₀ k').flatMap fun e => [false, true, true] ++ encK K e
  let stepCs := buildInterleavedChunks bndPre
    ((compIntPairs M₀ k').map fun p => (intWrapPre k' p.1, intWrapPost M₀ k' p.2))
  [c0, c1, c2, c3, c4, c5, c6, c7] ++ stepCs
/-- `perCell` subprogram for `compInitClauses M₀ x (k₀ + 1)`. -/
def emitPerCellProg (k₀ : ℕ) : EmitProg := let k' := k₀ + 1
  let K := k' + 3; let hk : k' + 1 < K := (by omega); let hk1 : k' + 2 < K := (by omega)
  let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, hk1⟩)
  let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, hk⟩)
  .loopM fun isFirst _ bit =>
    let idx := if isFirst then (if bit then 5 else 4) else (if bit then 7 else 6)
    [.lit [false, true, true]] ++
      inConcat (inConst K mk1) (inConcat (inConst K mkk)
        (inConcat (inPowBefore K (blkK K (k' + 1) hk))
          (inConcat (inConst K (noMarkGe K (k' + 1)))
            (inConcat [.fixedChunk idx] (inConcat (inConst K mkk) (inConst K .sigmaStar))))))
/-- Pre-`stepChunks` emission program for `nonAcceptingCompRegexFive M₀ x (k₀ + 1)`. -/
def emitPreCompProg (k₀ : ℕ) : EmitProg := let k' := k₀ + 1
  let K := k' + 3; let hk' : k' < K := (by omega); let hk : k' + 1 < K := (by omega)
  let hk1 : k' + 2 < K := (by omega); let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, hk1⟩)
  let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, hk⟩)
  let badEnds : SFRegex (SM73Alpha K) := (mk1.concat (SFRegex.sigmaStar.concat mk1)).compl
  let badFrameTop := emitBadFrameClausesProg K k' hk
    (epCompl K (emitBadFrame2Prog K k' hk')) (.fixedChunk 0) (.fixedChunk 1)
    (emitBfInc2Prog K k' hk)
  let badRowProg := epConcat (epConst K .sigmaStar) (epConcat (epConst K mk1)
    (epConcat (epInter K (epConst K (noMarkGe K (k' + 2))) badFrameTop)
      (epConcat (epConst K mk1) (epConst K .sigmaStar))))
  let tailProg := epConcat (epConst K mk1) (epConcat (epConst K mkk)
    (epConcat (epPowM K (blkK K (k' + 1) hk)) (epConcat (epConst K (noMarkGe K (k' + 2)))
      (epConcat (.fixedChunk 3) (epConcat (epConst K mkk)
        (epConcat (epConst K (noMarkGe K (k' + 2)))
          (epConcat (epConst K mk1) (epConst K .sigmaStar))))))))
  let preUnion (p : EmitProg) : EmitProg := .seq (.lit [false, true, true]) p
  .seq (.lit ([false, true, true] ++ encodeSFRegex (badMarkerRegex K)))
    (.seq (preUnion (epConst K badEnds))
      (.seq (preUnion (epConst K mk1))
        (.seq (preUnion badRowProg)
          (.seq (preUnion (.fixedChunk 2))
            (.seq (preUnion tailProg) (emitPerCellProg k₀))))))
/-- Half A Master Theorem: `emitPreCompProg k₀` followed by `interleaveWith` of `emitSameProg` across `(diagChunks M₀
  (k₀ + 1)).drop 8` produces `encodeSFRegex (nonAcceptingCompRegexFive M₀ x (k₀ + 1))` bit-for-bit on every nonempty
  input `x`! -/
theorem emitCompRegex_eval_eq (M₀ : SM73TM) (k₀ : ℕ) (x : List Bool) (hx : 1 ≤ x.length) :
    let k' := k₀ + 1; let K := k' + 3; let chunks := diagChunks M₀ k'
    (emitPreCompProg k₀).eval chunks x ++
      interleaveWith ((emitSameProg K k' (by omega)).eval chunks x) (chunks.drop 8) =
      encodeSFRegex (nonAcceptingCompRegexFive M₀ x k') := by
  intro k' K chunks; have hm : max 1 x.length = x.length := Nat.max_eq_right hx
  have hstep_ne : compStepSuccClauses M₀ x.length k' ≠ [] := by
    rw [compStepSuccClauses_eq_boundary_append_int]
    intro h; have := (List.append_eq_nil_iff.mp h).2; simp [compIntPairs] at this
  have hstep_eq : interleaveWith ((emitSameProg K k' (by omega)).eval chunks x) (chunks.drop 8) =
      encK K (SFRegex.unionList (compStepSuccClauses M₀ x.length k')) := by
    let pes := (compIntPairs M₀ k').map fun p =>
      ((intWrapPre k' p.1, intWrapPost M₀ k' p.2), compIntWrap M₀ x.length k' p.1 p.2)
    have hd8 : chunks.drop 8 = buildInterleavedChunks
        ((compBoundaryClauses M₀ k').flatMap fun e => [false, true, true] ++ encK K e)
        (pes.map Prod.fst) := by
      simp [chunks, diagChunks, pes, K, List.map_map, Function.comp_def]
    have hsnd : pes.map Prod.snd =
        (compIntPairs M₀ k').map (fun p => compIntWrap M₀ x.length k' p.1 p.2) := by
      simp [pes, List.map_map, Function.comp_def]
    rw [hd8, emitSameProg_eval chunks x hx K k' (by omega), compStepSuccClauses_eq_boundary_append_int,
      encK_unionList_append_nonempty K (compBoundaryClauses M₀ k') (by simp [compIntPairs]),
      ← hsnd,
      interleaveWith_buildInterleavedChunks K (encK K (Same K x.length k' (by omega))) pes _
        (by simp [pes, compIntPairs]) (fun pe hpe => by
          rcases List.mem_map.mp hpe with ⟨p, _, rfl⟩
          exact (encK_compIntWrap_split M₀ x.length k' p.1 p.2).symm)]
  have hbadF : (emitBadFrameClausesProg K k' (by omega)
      (epCompl K (emitBadFrame2Prog K k' (by omega))) (.fixedChunk 0) (.fixedChunk 1)
      (emitBfInc2Prog K k' (by omega))).eval chunks x =
      encK K (badFrameRegex K x.length (k' + 1) (by omega) (wCell M₀) (badCellRegex M₀ K)) := by
    dsimp only [badFrameRegex]
    exact emitBadFrameClausesProg_eval chunks x K k' (by omega) (wCell M₀) (badCellRegex M₀ K) _
      _ _ _ _ (by simp [emitBadFrame2Prog_eval chunks x hx K k' (by omega)])
      (by simp [chunks, diagChunks, EmitProg.eval, K])
      (by simp [chunks, diagChunks, EmitProg.eval, K])
      (emitBfInc2Prog_eval chunks x hx K k' (by omega) (wCell M₀) (by dsimp [k']; omega))
  have hperCell : (emitPerCellProg k₀).eval chunks x =
      ((List.finRange x.length).map fun i =>
        let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, by omega⟩)
        let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, by omega⟩)
        mk1.concat (mkk.concat (((blkK K (k' + 1) (by omega)).pow i.val).concat
          ((noMarkGe K (k' + 1)).concat ((notCellRegex M₀ K (initCellAt M₀ x i.val)).concat
            (mkk.concat .sigmaStar)))))).flatMap (fun e => [false, true, true] ++ encK K e) := by
    dsimp only [emitPerCellProg, EmitProg.eval]; rw [List.flatMap_map, List.flatMap_def]
    congr 1; rw [List.map_eq_map_iff]; intro i _
    have hidx : chunks.getD (if (i.val == 0) = true then if x[i.val] = true then 5 else 4
        else if x[i.val] = true then 7 else 6) [] =
        encK (k₀ + 1 + 3) (notCellRegex M₀ (k₀ + 1 + 3) (initCellAt M₀ x i.val)) := by
      have hget : x[i.val]? = some x[i.val] := List.getElem?_eq_getElem i.isLt; rw [initCellAt, hget]
      by_cases hi0 : i.val = 0 <;> cases hxi : x[i.val] <;>
        simp [hi0, chunks, diagChunks, k']
    simp only [evalInnerList_append, List.map_cons, List.map_nil, List.flatten_cons,
      List.flatten_nil, EmitOpInner.eval, inConcat_eval, inConst_eval, inPowBefore_eval,
      hidx, encK_concat, List.nil_append, List.append_assoc]; rfl
  have hcomp_eq : compDefectClauses M₀ x k' =
      ([(SFRegex.char (SM73Alpha.mark ⟨k' + 2, by omega⟩) |>.concat
            (SFRegex.sigmaStar.concat (.char (.mark ⟨k' + 2, by omega⟩)))).compl,
        .char (.mark ⟨k' + 2, by omega⟩),
        SFRegex.sigmaStar.concat ((SFRegex.char (.mark ⟨k' + 2, by omega⟩)).concat
          (((noMarkGe K (k' + 2)).sfInter
            (badFrameRegex K x.length (k' + 1) (by omega) (wCell M₀) (badCellRegex M₀ K))).concat
            ((SFRegex.char (.mark ⟨k' + 2, by omega⟩)).concat .sigmaStar))),
        compLastRowClause M₀ k',
        (SFRegex.char (.mark ⟨k' + 2, by omega⟩)).concat
          ((SFRegex.char (.mark ⟨k' + 1, by omega⟩)).concat
            (((blkK K (k' + 1) (by omega)).pow x.length).concat
              ((noMarkGe K (k' + 2)).concat
                ((notCellRegex M₀ K (none, .blank)).concat
                  ((SFRegex.char (.mark ⟨k' + 1, by omega⟩)).concat
                    ((noMarkGe K (k' + 2)).concat
                      ((SFRegex.char (.mark ⟨k' + 2, by omega⟩)).concat .sigmaStar))))))) ] ++
        (List.finRange x.length).map (fun i =>
          let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, by omega⟩)
          let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, by omega⟩)
          mk1.concat (mkk.concat (((blkK K (k' + 1) (by omega)).pow i.val).concat
            ((noMarkGe K (k' + 1)).concat ((notCellRegex M₀ K (initCellAt M₀ x i.val)).concat
              (mkk.concat .sigmaStar))))))) ++
      compStepSuccClauses M₀ x.length k' := by
    have hmap_max : ∀ (M : ℕ) (_hM : M = x.length),
        ((List.finRange M).map fun i : Fin M =>
          let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, by omega⟩)
          let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, by omega⟩)
          mk1.concat (mkk.concat (((blkK K (k' + 1) (by omega)).pow i.val).concat
            ((noMarkGe K (k' + 1)).concat ((notCellRegex M₀ K (initCellAt M₀ x i.val)).concat
              (mkk.concat .sigmaStar)))))) =
        ((List.finRange x.length).map fun i : Fin x.length =>
          let mk1 : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 2, by omega⟩)
          let mkk : SFRegex (SM73Alpha K) := .char (.mark ⟨k' + 1, by omega⟩)
          mk1.concat (mkk.concat (((blkK K (k' + 1) (by omega)).pow i.val).concat
            ((noMarkGe K (k' + 1)).concat ((notCellRegex M₀ K (initCellAt M₀ x i.val)).concat
              (mkk.concat .sigmaStar)))))) := by
      rintro _ rfl; rfl
    dsimp only [compDefectClauses, compInitClauses, K]; rw [hmap_max (max 1 x.length) hm]
    simp only [hm, List.cons_append, List.nil_append]; rfl
  have hrhs : encodeSFRegex (nonAcceptingCompRegexFive M₀ x k') =
      [false, true, true] ++ encodeSFRegex (badMarkerRegex K) ++
        encK K (SFRegex.unionList (compDefectClauses M₀ x k')) := rfl
  rw [hrhs, hcomp_eq, encK_unionList_append_nonempty K _ hstep_ne, ← hstep_eq]
  dsimp only [emitPreCompProg, k', K] at hbadF hperCell ⊢
  have hc2 : chunks.getD 2 [] = encK (k₀ + 1 + 3) (compLastRowClause M₀ (k₀ + 1)) := by
    simp [chunks, diagChunks, k']
  have hc3 : chunks.getD 3 [] = encK (k₀ + 1 + 3) (notCellRegex M₀ (k₀ + 1 + 3) (none, .blank)) := by
    simp [chunks, diagChunks, k']
  simp only [EmitProg.eval, epConcat_eval, epInter_eval, epConst_eval, epPowM_eval,
    hbadF, hperCell, hc2, hc3, List.flatMap_cons,
    encK_concat, encK_sfInter, encK_compl, List.cons_append, List.nil_append, List.append_assoc]

end PNP.SM73NonElementaryLowerBoundTheorem
