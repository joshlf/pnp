/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Wrathall76AlternatingQuantifierCore
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# `QBF_k` Completeness for Every Level `Σ_k^P` / `Π_k^P` (Wrathall 1976, Theorem 3.1)

This module formalizes Flagship Theorem 1 of Celia Wrathall, *"Complete sets and the
polynomial-time hierarchy"*, *Theoretical Computer Science* **3**(1):23–33 (October 1976),
`doi:10.1016/0304-3975(76)90062-1`: for every `k ≥ 1`, `k`-alternating quantified Boolean
formulas `QBF_k` (`B_k`, with 3-CNF matrix for odd `k` and 3-DNF matrix for even `k`) are
`≤_m^p`-complete for `Σ_k^P`, and their dual `co-QBF_k` are `≤_m^p`-complete for `Π_k^P`.

## Main Contents

1. **`QBF_k` / `co-QBF_k` Semantics, Fixed-Width Binary Codec, and Exact Membership (Section 2):**
   - Builds on the concrete circuits, 3-CNF/3-DNF evaluators, and dualized Tseitin compilation
     from `PNP.Wrathall76AlternatingQuantifierCore` (Section 6).
   - `QBFkInst k`, executable alternating evaluation `evalQBFk` / `evalCoQBFk`, duality
     `evalCoQBFk_dual`, linear fixed-width binary codec `encodeQBFk` / `decodeQBFk`,
     languages `QBFkLang k` and `coQBFkLang k`.
   - Exact membership theorems `qbfk_mem_sigma` (`∀ k ≥ 1, QBFkLang k ∈ Σ_k^P`) and
     `coQBFk_mem_pi` (`∀ k ≥ 1, coQBFkLang k ∈ Π_k^P`).
2. **Uniform `GateTemplate` Compilation of `WordProg` / `BoolProg` (Sections 3–4):**
   - Concrete 4-constructor uniform circuit-family language `GateTemplate` with polynomial-time
     `WordProg` emitter `emitTseitin` (`evalW_emitTseitin`) directly producing the binary Tseitin
     3-CNF / 3-DNF encoding with zero duplication.
   - Complete structural compilation of every `WordProg` and `BoolProg` constructor into a
     `GateTemplate` over contiguous `BufLayout` buffers (`compileW`, `compileB`).
3. **Flagship Theorem 1 (`sigma_reduces_to_qbfk`, `wrathall76_qbfk_complete_for_all_k`, Section 5):**
   - Constructive `≤_m^p`-hardness for every `k ≥ 1`, absorbing all auxiliary Tseitin gate
     wires into the innermost quantifier block (`∃ z` for odd `k`, `∀ z` for even `k`) with
     zero extra alternations, and `k = 1` specialization recovering 3-SAT (`NP`-completeness)
     and 3-DNF-TAUT (`co-NP`-completeness).
-/

set_option autoImplicit false

namespace PNP.Wrathall76QBFkCompletenessCore

open PNP.Wrathall76AlternatingQuantifierCore

/-! ## Section 2: `QBF_k` / `co-QBF_k` Semantics, Binary Codec, and Membership (`QBF_k ∈ Σ_k^P`) -/
/-- A concrete `k`-alternating Quantified Boolean Formula instance (`B_k` in Wrathall 1976):
`k` alternating variable blocks `(B_0, ..., B_{k-1})` of lengths `blockLens i`, literal bit-width
`litWidth`, and a 3-literal matrix (3-CNF when `k` is odd, 3-DNF when `k` is even for `Σ_k`). -/
structure QBFkInst (k : ℕ) where
  /- Number of Boolean variables in each of the `k` alternating blocks. -/
  blockLens : Fin k → ℕ
  /- Fixed bit-width used to encode literal variable indices. -/
  litWidth : ℕ
  /- Propositional matrix (3-CNF clauses for odd `k`, 3-DNF cubes for even `k` in `QBF_k`). -/
  matrix : List Clause3
/-- All words of exact length `m`. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | m + 1 =>
    let prev := wordsOfLen m
    prev.map (false :: ·) ++ prev.map (true :: ·)
/-- `w ∈ wordsOfLen m ↔ w.length = m`. -/
theorem mem_wordsOfLen_iff (m : ℕ) : ∀ w : Word, w ∈ wordsOfLen m ↔ w.length = m := by
  induction m with
  | zero => intro w; cases w <;> simp [wordsOfLen]
  | succ m ih =>
    intro w
    cases w with
    | nil => simp [wordsOfLen]
    | cons b bs =>
      simp only [wordsOfLen, List.mem_append, List.mem_map, List.length_cons, ih]
      cases b
      · constructor
        · rintro (⟨u, hu, hEq⟩ | ⟨u, _, hEq⟩)
          · injection hEq with _ htl; subst htl; omega
          · cases hEq
        · intro h; left; exact ⟨bs, by omega, rfl⟩
      · constructor
        · rintro (⟨u, _, hEq⟩ | ⟨u, hu, hEq⟩)
          · cases hEq
          · injection hEq with _ htl; subst htl; omega
        · intro h; right; exact ⟨bs, by omega, rfl⟩
/-- Executable alternating block evaluator over `k` exact-length Boolean variable blocks. -/
def evalQBFBlocksBool : (k : ℕ) → Bool → (Fin k → ℕ) → (Word → Bool) → Word → Bool
  | 0, _, _, mat, acc => mat acc
  | k + 1, true, lens, mat, acc =>
    (wordsOfLen (lens 0)).any fun y =>
      evalQBFBlocksBool k false (fun i => lens i.succ) mat (acc ++ y)
  | k + 1, false, lens, mat, acc =>
    (wordsOfLen (lens 0)).all fun y =>
      evalQBFBlocksBool k true (fun i => lens i.succ) mat (acc ++ y)
/-- Propositional alternating block semantics over `k` exact-length Boolean variable blocks. -/
def evalQBFBlocksProp : (k : ℕ) → Bool → (Fin k → ℕ) → (Word → Bool) → Word → Prop
  | 0, _, _, mat, acc => mat acc = true
  | k + 1, true, lens, mat, acc =>
    ∃ y : Word, y.length = lens 0 ∧ evalQBFBlocksProp k false (fun i => lens i.succ) mat (acc ++ y)
  | k + 1, false, lens, mat, acc =>
    ∀ y : Word, y.length = lens 0 → evalQBFBlocksProp k true (fun i => lens i.succ) mat (acc ++ y)
/-- Exact equivalence between executable `evalQBFBlocksBool` and `evalQBFBlocksProp`. -/
theorem evalQBFBlocksBool_eq_true_iff : ∀ (k : ℕ) (ex : Bool) (lens : Fin k → ℕ) (mat : Word → Bool) (acc : Word),
      evalQBFBlocksBool k ex lens mat acc = true ↔ evalQBFBlocksProp k ex lens mat acc
  | 0, _, _, _, _ => Iff.rfl
  | k + 1, true, lens, mat, acc => by
    simp only [evalQBFBlocksBool, evalQBFBlocksProp, List.any_eq_true, mem_wordsOfLen_iff]
    exact exists_congr fun y => and_congr_right fun _ =>
      evalQBFBlocksBool_eq_true_iff k false (fun i => lens i.succ) mat (acc ++ y)
  | k + 1, false, lens, mat, acc => by
    simp only [evalQBFBlocksBool, evalQBFBlocksProp, List.all_eq_true, mem_wordsOfLen_iff]
    exact forall_congr' fun y => imp_congr_right fun _ =>
      evalQBFBlocksBool_eq_true_iff k true (fun i => lens i.succ) mat (acc ++ y)
/-- Negation duality for `evalQBFBlocksBool`. -/
theorem evalQBFBlocksBool_not : ∀ (k : ℕ) (ex : Bool) (lens : Fin k → ℕ) (mat : Word → Bool) (acc : Word),
      evalQBFBlocksBool k (!ex) lens (fun w => !(mat w)) acc = !(evalQBFBlocksBool k ex lens mat acc)
  | 0, _, _, _, _ => rfl
  | k + 1, true, lens, mat, acc => by
    simp only [Bool.not_true, evalQBFBlocksBool]; rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, Bool.not_eq_true', List.any_eq_false]
    refine forall_congr' fun y => imp_congr_right fun _ => ?_
    have ih := evalQBFBlocksBool_not k false (fun i => lens i.succ) mat (acc ++ y)
    simp only [Bool.not_false] at ih; rw [ih]
    cases evalQBFBlocksBool k false (fun i => lens i.succ) mat (acc ++ y) <;> simp
  | k + 1, false, lens, mat, acc => by
    simp only [Bool.not_false, evalQBFBlocksBool]; rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, Bool.not_eq_true', List.all_eq_false]
    refine exists_congr fun y => and_congr_right fun _ => ?_
    have ih := evalQBFBlocksBool_not k true (fun i => lens i.succ) mat (acc ++ y)
    simp only [Bool.not_true] at ih; rw [ih]
    cases evalQBFBlocksBool k true (fun i => lens i.succ) mat (acc ++ y) <;> simp
/-- Matrix evaluator for `QBF_k`: 3-CNF when `k` is odd (`k % 2 = 1`), 3-DNF when `k` is even. -/
def qbfkMatrixEval (k : ℕ) (cs : List Clause3) (a : Word) : Bool :=
  if k % 2 = 1 then evalCNF3 a cs else evalDNF3 a cs
/-- Matrix evaluator for `co-QBF_k`: 3-DNF when `k` is odd, 3-CNF when `k` is even. -/
def coQBFkMatrixEval (k : ℕ) (cs : List Clause3) (a : Word) : Bool :=
  if k % 2 = 1 then evalDNF3 a cs else evalCNF3 a cs
/-- Exact Boolean semantics of `QBF_k` (starting with `∃`). -/
def evalQBFk (k : ℕ) (φ : QBFkInst k) : Bool := evalQBFBlocksBool k true φ.blockLens (qbfkMatrixEval k φ.matrix) []
/-- Exact Boolean semantics of `co-QBF_k` (starting with `∀`). -/
def evalCoQBFk (k : ℕ) (φ : QBFkInst k) : Bool :=
  evalQBFBlocksBool k false φ.blockLens (coQBFkMatrixEval k φ.matrix) []
/-- De Morgan dual of a `QBFkInst k`: negates every literal in the matrix. -/
def QBFkInst.dual {k : ℕ} (φ : QBFkInst k) : QBFkInst k := ⟨φ.blockLens, φ.litWidth, φ.matrix.map Clause3.neg⟩
/-- Exact `QBF_k` ↔ `co-QBF_k` duality: `evalCoQBFk k φ.dual = !(evalQBFk k φ)`. -/
theorem evalCoQBFk_dual (k : ℕ) (φ : QBFkInst k) : evalCoQBFk k φ.dual = !(evalQBFk k φ) := by
  unfold evalCoQBFk evalQBFk QBFkInst.dual
  have hmat : coQBFkMatrixEval k (φ.matrix.map Clause3.neg) =
      fun a => !(qbfkMatrixEval k φ.matrix a) := by
    funext a
    unfold coQBFkMatrixEval qbfkMatrixEval
    split_ifs
    · exact evalDNF3_map_neg a φ.matrix
    · exact evalCNF3_map_neg a φ.matrix
  rw [hmat]; exact evalQBFBlocksBool_not k true φ.blockLens (qbfkMatrixEval k φ.matrix) []

/-! ### Fixed-Width Binary Codec for `QBFkInst k` -/
/-- Well-formedness predicate for binary serialization of a `QBFkInst k`: every literal index
fits in `litWidth` bits (`varIdx < 2 ^ litWidth`). -/
def QBFkInst.BoundedVars {k : ℕ} (φ : QBFkInst k) : Prop := ∀ c ∈ φ.matrix, c.l₁.varIdx < 2 ^ φ.litWidth ∧
    c.l₂.varIdx < 2 ^ φ.litWidth ∧
    c.l₃.varIdx < 2 ^ φ.litWidth
/-- Encodes `k` block lengths as nested `pairWord` of unary strings `1^{m_i}`. -/
def encodeBlockLens : (k : ℕ) → (Fin k → ℕ) → Word
  | 0, _ => []
  | k + 1, bs => pairWord (List.replicate (bs 0) true) (encodeBlockLens k (fun i => bs i.succ))
/-- Decodes `k` unary block lengths from `encodeBlockLens`. -/
def decodeBlockLens : (k : ℕ) → Word → Option (Fin k → ℕ)
  | 0, [] => some Fin.elim0
  | 0, _ :: _ => none
  | k + 1, w =>
    match unpairWord w with
    | none => none
    | some (u, rest) =>
      if u.all (· == true) then
        match decodeBlockLens k rest with
        | none => none
        | some tl => some (Fin.cases u.length tl)
      else none
/-- Round-trip law for `decodeBlockLens (encodeBlockLens k bs)`. -/
@[simp] theorem decodeBlockLens_encodeBlockLens :
    ∀ (k : ℕ) (bs : Fin k → ℕ), decodeBlockLens k (encodeBlockLens k bs) = some bs
  | 0, bs => by
    simp only [encodeBlockLens, decodeBlockLens, Option.some.injEq]
    funext i; exact Fin.elim0 i
  | k + 1, bs => by
    have hall : (List.replicate (bs 0) true).all (· == true) = true := by simp
    simp only [encodeBlockLens, decodeBlockLens, unpairWord_pairWord, hall, ↓reduceIte,
      decodeBlockLens_encodeBlockLens k, List.length_replicate, Option.some.injEq]
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
private theorem decodeLit_encodeLit {W : ℕ} {l : Literal} (h : l.varIdx < 2 ^ W) :
    decodeLit W (encodeLit W l) = l := by
  simp only [encodeLit, decodeLit, List.take_of_length_le (by simp : (natToBits W l.varIdx).length ≤ W),
    bitsToNat_natToBits_of_lt h]
private theorem decodeClause3_encodeClause3 {W : ℕ} {c : Clause3}
    (h1 : c.l₁.varIdx < 2 ^ W) (h2 : c.l₂.varIdx < 2 ^ W) (h3 : c.l₃.varIdx < 2 ^ W) :
    decodeClause3 W (encodeClause3 W c) = c := by
  dsimp only [decodeClause3, encodeClause3]; have hlen1 : (encodeLit W c.l₁).length = W + 1 := encodeLit_length W c.l₁
  have hlen2 : (encodeLit W c.l₂).length = W + 1 := encodeLit_length W c.l₂
  have hlen3 : (encodeLit W c.l₃).length = W + 1 := encodeLit_length W c.l₃
  have ht1 : (encodeLit W c.l₁ ++ encodeLit W c.l₂ ++ encodeLit W c.l₃).take (W + 1) =
      encodeLit W c.l₁ := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hd1 : (encodeLit W c.l₁ ++ encodeLit W c.l₂ ++ encodeLit W c.l₃).drop (W + 1) =
      encodeLit W c.l₂ ++ encodeLit W c.l₃ := by
    rw [List.append_assoc, List.drop_append_of_le_length (by omega),
      List.drop_of_length_le (by omega), List.nil_append]
  have ht2 : (encodeLit W c.l₂ ++ encodeLit W c.l₃).take (W + 1) = encodeLit W c.l₂ := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hd2 : (encodeLit W c.l₁ ++ encodeLit W c.l₂ ++ encodeLit W c.l₃).drop (2 * (W + 1)) =
      encodeLit W c.l₃ := by
    have hlen12 : (encodeLit W c.l₁ ++ encodeLit W c.l₂).length = 2 * (W + 1) := by simp [hlen1, hlen2]; omega
    rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]
  have ht3 : (encodeLit W c.l₃).take (W + 1) = encodeLit W c.l₃ :=
    List.take_of_length_le (by omega)
  rw [ht1, hd1, ht2, hd2, ht3, decodeLit_encodeLit h1, decodeLit_encodeLit h2, decodeLit_encodeLit h3]
private theorem decodeMatrix_encodeMatrix (W : ℕ) : ∀ cs : List Clause3,
      (∀ c ∈ cs, c.l₁.varIdx < 2 ^ W ∧ c.l₂.varIdx < 2 ^ W ∧ c.l₃.varIdx < 2 ^ W) →
      decodeMatrix W cs.length (encodeMatrix W cs) = cs
  | [], _ => rfl
  | c :: cs, h => by
    have hc := h c (List.mem_cons_self ..)
    have hcs := decodeMatrix_encodeMatrix W cs fun d hd => h d (List.mem_cons_of_mem _ hd)
    simp only [List.length_cons, decodeMatrix, encodeMatrix, List.flatMap_cons]
    have hlen : (encodeClause3 W c).length = 3 * (W + 1) := encodeClause3_length W c
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
      List.nil_append, decodeClause3_encodeClause3 hc.1 hc.2.1 hc.2.2]
    exact congrArg (List.cons c) hcs
/-- Linear fixed-width binary encoding of a `QBFkInst k`. -/
def encodeQBFk (k : ℕ) (φ : QBFkInst k) : Word := pairWord
    (pairWord (encodeBlockLens k φ.blockLens) (List.replicate φ.litWidth true))
    (pairWord (List.replicate φ.matrix.length true) (encodeMatrix φ.litWidth φ.matrix))
/-- Exact inverse decoder for `encodeQBFk k`; returns `none` on malformed words. -/
def decodeQBFk (k : ℕ) (w : Word) : Option (QBFkInst k) :=
  match unpairWord w with
  | none => none
  | some (hdr, bodyPair) =>
    match unpairWord hdr, unpairWord bodyPair with
    | some (blocksW, wUnary), some (cntUnary, bodyW) =>
      if wUnary.all (· == true) && cntUnary.all (· == true) &&
          decide (bodyW.length = cntUnary.length * (3 * (wUnary.length + 1))) then
        match decodeBlockLens k blocksW with
        | none => none
        | some lens => some ⟨lens, wUnary.length, decodeMatrix wUnary.length cntUnary.length bodyW⟩
      else none
    | _, _ => none
/-- Exact round-trip theorem: `decodeQBFk k (encodeQBFk k φ) = some φ` for every bounded-var instance `φ`. -/
theorem decodeQBFk_encodeQBFk {k : ℕ} {φ : QBFkInst k} (hb : φ.BoundedVars) :
    decodeQBFk k (encodeQBFk k φ) = some φ := by
  have hallW : (List.replicate φ.litWidth true).all (· == true) = true := by simp
  have hallC : (List.replicate φ.matrix.length true).all (· == true) = true := by simp
  simp only [decodeQBFk, encodeQBFk, unpairWord_pairWord, hallW, hallC,
    List.length_replicate, encodeMatrix_length, decide_true, Bool.and_self, ↓reduceIte,
    decodeBlockLens_encodeBlockLens, decodeMatrix_encodeMatrix φ.litWidth φ.matrix hb]
/-- The `QBF_k` decision language over raw binary words (malformed words are rejected). -/
def QBFkLang (k : ℕ) : Lang := fun w =>
  match decodeQBFk k w with
  | none => false
  | some φ => evalQBFk k φ
/-- The `co-QBF_k` decision language over raw binary words (malformed words are rejected). -/
def coQBFkLang (k : ℕ) : Lang := fun w =>
  match decodeQBFk k w with
  | none => false
  | some φ => evalCoQBFk k φ
/-- `QBFkLang k` evaluated on a well-formed encoding equals `evalQBFk k φ`. -/
@[simp] theorem qbfkLang_encode {k : ℕ} {φ : QBFkInst k} (hb : φ.BoundedVars) :
    QBFkLang k (encodeQBFk k φ) = evalQBFk k φ := by
  simp [QBFkLang, decodeQBFk_encodeQBFk hb]
/-- `coQBFkLang k` evaluated on a well-formed encoding equals `evalCoQBFk k φ`. -/
@[simp] theorem coQBFkLang_encode {k : ℕ} {φ : QBFkInst k} (hb : φ.BoundedVars) :
    coQBFkLang k (encodeQBFk k φ) = evalCoQBFk k φ := by
  simp [coQBFkLang, decodeQBFk_encodeQBFk hb]

/-! ### Concrete `PolyTimeMachine` Matrix Verifier and Exact Membership `QBF_k ∈ Σ_k^P` -/
/-- `BoolProg` checking that every bit of `u` is `true`. -/
def allTrueProg (u : WordProg) : BoolProg := .comp (.forAllIdx .inputLen (.bitAt .id (.unaryExpr (.loopVar 0)))) u
private theorem evalB_allTrueProg (u : WordProg) (x : Word) (env : List ℕ) :
    evalB (allTrueProg u) x env = (evalW u x env).all (· == true) := by
  rw [Bool.eq_iff_iff]
  simp only [allTrueProg, evalB, evalB_bitAt, evalW, List.all_eq_true, List.mem_range, PolyNatExpr.eval]
  constructor
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb; have h1 := h i hi
    simp only [List.length_replicate, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hi] at h1
    simp [h1]
  · intro h i hi
    have h1 := h ((evalW u x env)[i]) (List.getElem_mem hi); simp only [beq_iff_eq] at h1
    simp only [List.length_replicate, List.getD_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some, List.getElem?_eq_getElem hi, h1]
/-- `WordProg` iterating `WordProg.snd` `m` times. -/
def iterSndProg : ℕ → WordProg → WordProg
  | 0, w => w
  | m + 1, w => .snd (iterSndProg m w)
/-- `BoolProg` checking that `blocksW` is a valid `k`-element `encodeBlockLens` encoding. -/
def validBlocksProg : ℕ → WordProg → BoolProg
  | 0, w => .eqWord w (.const [])
  | k + 1, w => .and (.and (.isPair w) (allTrueProg (.fst w))) (validBlocksProg k (.snd w))
private theorem evalB_validBlocksProg : ∀ (k : ℕ) (w : WordProg) (x : Word),
      evalB (validBlocksProg k w) x [] = (decodeBlockLens k (evalW w x [])).isSome
  | 0, w, x => by
    simp only [validBlocksProg, evalB, evalW]
    cases evalW w x [] <;> simp [decodeBlockLens]
  | k + 1, w, x => by
    simp only [validBlocksProg, evalB, evalB_allTrueProg, evalB_validBlocksProg k (.snd w) x]
    simp only [evalW, decodeBlockLens]
    cases hu : unpairWord (evalW w x []) with
    | none => simp [fstWord, sndWord, hu]
    | some p =>
      rcases p with ⟨u, rest⟩
      simp only [fstWord, sndWord, hu, Option.isSome_some, Bool.true_and]
      cases hall : u.all (· == true)
      · simp
      · simp only [Bool.true_and, ↓reduceIte]
        cases decodeBlockLens k rest <;> rfl
/-- Extracts the `i`-th unary block length word from `blocksW` (for `i < k`). -/
def nthBlockLenProg (i : ℕ) (blocksW : WordProg) : WordProg := .fst (iterSndProg i blocksW)
private theorem evalW_iterFstProg_local (m : ℕ) (w : WordProg) (z : Word) (env : List ℕ) :
    evalW (iterFstProg m w) z env = iterFstWord m (evalW w z env) := by
  induction m with
  | zero => rfl
  | succ m ih => simp [iterFstProg, iterFstWord, evalW, ih]
private theorem evalW_nthBlockLenProg : ∀ (k : ℕ) (i : Fin k) (blocksW : WordProg) (x : Word) (lens : Fin k → ℕ),
      decodeBlockLens k (evalW blocksW x []) = some lens →
      (evalW (nthBlockLenProg i.val blocksW) x []).length = lens i
  | 0, i, _, _, _, _ => Fin.elim0 i
  | k + 1, i, blocksW, x, lens, hdec => by
    simp only [decodeBlockLens] at hdec
    cases hu : unpairWord (evalW blocksW x []) with
    | none => simp [hu] at hdec
    | some p =>
      rcases p with ⟨u, rest⟩
      simp only [hu] at hdec
      split at hdec
      · cases hd : decodeBlockLens k rest with
        | none => simp [hd] at hdec
        | some tl =>
          simp only [hd, Option.some.injEq] at hdec; subst hdec
          refine Fin.cases ?_ (fun j => ?_) i
          · simp [nthBlockLenProg, iterSndProg, evalW, fstWord, hu]
          · have ih := evalW_nthBlockLenProg k j (.snd blocksW) x tl (by
              simpa [evalW, sndWord, hu] using hd)
            have hshift : ∀ (m : ℕ) (wp : WordProg),
                evalW (iterSndProg (m + 1) wp) x [] = evalW (iterSndProg m (.snd wp)) x [] := by
              intro m wp
              induction m with
              | zero => rfl
              | succ m ihm =>
                change sndWord (evalW (iterSndProg (m + 1) wp) x []) = sndWord (evalW (iterSndProg m (.snd wp)) x [])
                rw [ihm]
            simp only [Fin.val_succ, nthBlockLenProg, evalW, hshift]; exact ih
      · cases hdec
/-- `BoolProg` verifying that the raw input word `w` decodes cleanly via `decodeQBFk k`. -/
def validQBFkHeaderProg (k : ℕ) (w : WordProg) : BoolProg :=
  let hdr := .fst w; let bodyPair := .snd w; let blocksW := .fst hdr; let wUnary := .snd hdr
  let cntUnary := .fst bodyPair; let bodyW := .snd bodyPair
  let expectedLen := .mulUnary cntUnary (.mulUnary (.const [true, true, true]) (.cons true wUnary))
  .and (.and (.and (.and (.and (.and (.isPair w) (.isPair hdr)) (.isPair bodyPair))
    (allTrueProg wUnary)) (allTrueProg cntUnary))
    (.and (.leLen bodyW expectedLen) (.leLen expectedLen bodyW)))
    (validBlocksProg k blocksW)
private theorem evalB_validQBFkHeaderProg (k : ℕ) (w : WordProg) (x : Word) :
    evalB (validQBFkHeaderProg k w) x [] = (decodeQBFk k (evalW w x [])).isSome := by
  simp only [validQBFkHeaderProg, evalB, evalB_allTrueProg, evalB_validBlocksProg, evalW, evalW_cons]
  unfold decodeQBFk
  cases hu : unpairWord (evalW w x []) with
  | none => simp [fstWord, sndWord, hu]
  | some p =>
    rcases p with ⟨hdr, bodyPair⟩
    simp only [fstWord, sndWord, hu, Option.isSome_some, Bool.true_and]
    cases hu1 : unpairWord hdr with
    | none => simp
    | some p1 =>
      rcases p1 with ⟨blocksW, wUnary⟩
      cases hu2 : unpairWord bodyPair with
      | none => simp
      | some p2 =>
        rcases p2 with ⟨cntUnary, bodyW⟩
        simp only [Option.isSome_some, Bool.true_and, List.length_replicate, List.length_cons, List.length_nil]
        have h3 : (0 + 1 + 1 + 1 : ℕ) = 3 := rfl; rw [h3]
        have heq : (decide (bodyW.length ≤ cntUnary.length * (3 * (wUnary.length + 1))) &&
            decide (cntUnary.length * (3 * (wUnary.length + 1)) ≤ bodyW.length)) =
            decide (bodyW.length = cntUnary.length * (3 * (wUnary.length + 1))) := by
          rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
        rw [Bool.and_assoc, Bool.and_assoc, Bool.and_assoc, ← Bool.and_assoc (decide _), heq]
        cases hw : wUnary.all (· == true) <;> cases hc : cntUnary.all (· == true) <;>
          cases hl : decide (bodyW.length = cntUnary.length * (3 * (wUnary.length + 1)))
        all_goals simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, Option.isSome_none]
        cases decodeBlockLens k blocksW <;> rfl
/-- Concatenates the `k` nested witness words from `pairWord (... (pairWord x y_0) ...) y_{k-1}`
in order `y_0 ++ y_1 ++ ... ++ y_{k-1}`. -/
def concatWitnessesProg : ℕ → WordProg → WordProg
  | 0, _ => .const []
  | k + 1, z => .append (concatWitnessesProg k (.fst z)) (.snd z)
private theorem evalW_concatWitnessesProg_indep : ∀ (r : ℕ) (p : WordProg) (z : Word) (env : List ℕ),
      (∀ e : List ℕ, evalW p z e = evalW p z []) →
      evalW (concatWitnessesProg r p) z env = evalW (concatWitnessesProg r p) z []
  | 0, _, _, _, _ => rfl
  | r + 1, p, z, env, hp => by
    simp only [concatWitnessesProg, evalW, hp env]
    rw [evalW_concatWitnessesProg_indep r (.fst p) z env (fun e => by simp [evalW, hp e])]
private theorem evalW_concatWitnessesProg_succ (r : ℕ) : ∀ (p : WordProg) (z : Word),
      evalW (concatWitnessesProg (r + 1) p) z [] =
        sndWord (iterFstWord r (evalW p z [])) ++ evalW (concatWitnessesProg r p) z [] := by
  induction r with
  | zero => intro p z; simp [concatWitnessesProg, evalW, iterFstWord]
  | succ r ih =>
    intro p z; change evalW (concatWitnessesProg (r + 1) (.fst p)) z [] ++ sndWord (evalW p z []) = _
    rw [ih (.fst p) z]
    have hfst : iterFstWord r (evalW (.fst p) z []) = iterFstWord (r + 1) (evalW p z []) := by
      clear ih; simp only [evalW]
      generalize evalW p z [] = w
      induction r generalizing w with
      | zero => rfl
      | succ r ihr =>
        change fstWord (iterFstWord r (fstWord w)) = fstWord (iterFstWord (r + 1) w); rw [ihr]
    rw [hfst, List.append_assoc]; rfl
/-- Evaluates literal `(3 * loopVar 0 + litOff)` of `bodyW` against assignment `assignW`. -/
def evalMatrixLitProg (bodyW wUnary assignW : WordProg) (litOff : ℕ) : BoolProg :=
  let litIdx : WordProg :=
    .unaryExpr (.add (.mul (.const 3) (.loopVar 0)) (.const litOff))
  let litStart : WordProg := .mulUnary litIdx (.cons true wUnary); let polBit : BoolProg := .bitAt bodyW litStart
  let varBits : WordProg := .slice bodyW (.cons true litStart) wUnary
  let valBit : BoolProg := .bitAtBin assignW varBits
  .or (.and valBit polBit) (.and (.not valBit) (.not polBit))
private theorem list_drop_eq_cons_getElem {α : Type} :
    ∀ (l : List α) {i : ℕ} (hi : i < l.length), l.drop i = l[i] :: l.drop (i + 1)
  | [], _, hi => by cases hi
  | a :: _, 0, _ => rfl
  | _ :: as, i + 1, hi => list_drop_eq_cons_getElem as (by simpa using hi)
private theorem evalLit_decodeMatrix_getElem (W : ℕ) (assign : Word) : ∀ (C : ℕ) (bodyW : Word) (c : ℕ),
      bodyW.length = C * (3 * (W + 1)) → c < C →
      let cw := 3 * (W + 1); let cl := (decodeMatrix W C bodyW).getD c (mkUnit3 ⟨0, false⟩)
      (evalLit assign cl.l₁ = ((assign.getD (bitsToNat ((bodyW.drop (c * cw + 1)).take W)) false) ==
          bodyW.getD (c * cw) false)) ∧
      (evalLit assign cl.l₂ = ((assign.getD (bitsToNat ((bodyW.drop (c * cw + (W + 1) + 1)).take W)) false) ==
          bodyW.getD (c * cw + (W + 1)) false)) ∧
      (evalLit assign cl.l₃ = ((assign.getD (bitsToNat ((bodyW.drop (c * cw + 2 * (W + 1) + 1)).take W)) false) ==
          bodyW.getD (c * cw + 2 * (W + 1)) false))
  | 0, _, _, _, hc => by cases hc
  | C + 1, bodyW, 0, hlen, _ => by
    have hcw : 3 * (W + 1) ≤ bodyW.length := by
      have h1 : (C + 1) * (3 * (W + 1)) = C * (3 * (W + 1)) + 3 * (W + 1) := by ring
      omega
    have hlit : ∀ (off : ℕ), off + (W + 1) ≤ 3 * (W + 1) →
        evalLit assign (decodeLit W (((bodyW.take (3 * (W + 1))).drop off).take (W + 1))) =
        ((assign.getD (bitsToNat ((bodyW.drop (off + 1)).take W)) false) == bodyW.getD off false) := by
      intro off hoff
      have hlt : off < bodyW.length := by omega
      have hdrop : ((bodyW.take (3 * (W + 1))).drop off).take (W + 1) =
          (bodyW.drop off).take (W + 1) := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      rw [hdrop, list_drop_eq_cons_getElem bodyW hlt, List.take_succ_cons, decodeLit]
      simp only [evalLit, List.take_take, Nat.min_self, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlt, Option.getD_some]
    simp only [decodeMatrix, List.getD_cons_zero, decodeClause3, Nat.zero_mul, Nat.zero_add]; refine ⟨?_, ?_, ?_⟩
    · simpa using hlit 0 (by omega)
    · simpa using hlit (W + 1) (by omega)
    · simpa using hlit (2 * (W + 1)) (by omega)
  | C + 1, bodyW, c + 1, hlen, hc => by
    have hlen' : (bodyW.drop (3 * (W + 1))).length = C * (3 * (W + 1)) := by
      have h1 : (C + 1) * (3 * (W + 1)) = C * (3 * (W + 1)) + 3 * (W + 1) := by ring
      rw [List.length_drop, hlen, h1]; omega
    have ih := evalLit_decodeMatrix_getElem W assign C (bodyW.drop (3 * (W + 1))) c hlen' (by omega)
    simp only [decodeMatrix, List.drop_drop, List.getD_eq_getElem?_getD, List.getElem?_drop] at ih ⊢
    have h1 : 3 * (W + 1) + (c * (3 * (W + 1)) + 1) = (c + 1) * (3 * (W + 1)) + 1 := by ring
    have h2 : 3 * (W + 1) + c * (3 * (W + 1)) = (c + 1) * (3 * (W + 1)) := by ring
    have h3 : 3 * (W + 1) + (c * (3 * (W + 1)) + (W + 1) + 1) =
        (c + 1) * (3 * (W + 1)) + (W + 1) + 1 := by ring
    have h4 : 3 * (W + 1) + (c * (3 * (W + 1)) + (W + 1)) =
        (c + 1) * (3 * (W + 1)) + (W + 1) := by ring
    have h5 : 3 * (W + 1) + (c * (3 * (W + 1)) + 2 * (W + 1) + 1) =
        (c + 1) * (3 * (W + 1)) + 2 * (W + 1) + 1 := by ring
    have h6 : 3 * (W + 1) + (c * (3 * (W + 1)) + 2 * (W + 1)) =
        (c + 1) * (3 * (W + 1)) + 2 * (W + 1) := by ring
    rw [h1, h2, h3, h4, h5, h6] at ih; exact ih
private theorem decodeMatrix_length (W : ℕ) : ∀ (C : ℕ) (bodyW : Word), (decodeMatrix W C bodyW).length = C
  | 0, _ => rfl
  | C + 1, bodyW => by simp [decodeMatrix, decodeMatrix_length W C]
/-- `BoolProg` evaluating the matrix of a valid encoded `QBF_k` instance `xW` on assignment `assignW`
(`isCNF = true` for 3-CNF, `false` for 3-DNF). -/
def evalDecodedMatrixProg (isCNF : Bool) (xW assignW : WordProg) : BoolProg :=
  let wUnary := .snd (.fst xW); let cntUnary := .fst (.snd xW); let bodyW := .snd (.snd xW)
  let l1 := evalMatrixLitProg bodyW wUnary assignW 0; let l2 := evalMatrixLitProg bodyW wUnary assignW 1
  let l3 := evalMatrixLitProg bodyW wUnary assignW 2
  let inRange := .leLen (.cons true (.unaryExpr (.loopVar 0))) cntUnary
  if isCNF then
    .forAllIdx .inputLen (.or (.not inRange) (.or (.or l1 l2) l3))
  else
    .existsIdx .inputLen (.and inRange (.and (.and l1 l2) l3))
private theorem evalB_evalDecodedMatrixProg (isCNF : Bool) (xW assignW : WordProg) (z : Word) {k : ℕ} {φ : QBFkInst k}
    (hxEnv : ∀ c : ℕ, evalW xW z [c] = evalW xW z []) (haEnv : ∀ c : ℕ, evalW assignW z [c] = evalW assignW z [])
    (hdec : decodeQBFk k (evalW xW z []) = some φ) (hlenLe : φ.matrix.length ≤ z.length) :
    evalB (evalDecodedMatrixProg isCNF xW assignW) z [] =
      (if isCNF then evalCNF3 (evalW assignW z []) φ.matrix else evalDNF3 (evalW assignW z []) φ.matrix) := by
  unfold decodeQBFk at hdec
  cases hu : unpairWord (evalW xW z []) with
  | none => simp [hu] at hdec
  | some p =>
    rcases p with ⟨hdr, bodyPair⟩; simp only [hu] at hdec
    cases hu1 : unpairWord hdr with
    | none => simp [hu1] at hdec
    | some p1 =>
      rcases p1 with ⟨blocksW, wUnary⟩
      cases hu2 : unpairWord bodyPair with
      | none => simp [hu1, hu2] at hdec
      | some p2 =>
        rcases p2 with ⟨cntUnary, bodyW⟩; simp only [hu1, hu2] at hdec
        split at hdec
        · rename_i hcond
          cases hdb : decodeBlockLens k blocksW with
          | none => simp [hdb] at hdec
          | some lens =>
            simp only [hdb, Option.some.injEq] at hdec; subst hdec
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
            set M := decodeMatrix wUnary.length cntUnary.length bodyW
            have hmatLen : M.length = cntUnary.length := decodeMatrix_length wUnary.length cntUnary.length bodyW
            have hcntLe : cntUnary.length ≤ z.length := by rwa [hmatLen] at hlenLe
            have hlitEq : ∀ (c : ℕ) (hclt : c < M.length),
                evalB (evalMatrixLitProg (.snd (.snd xW)) (.snd (.fst xW)) assignW 0) z [c] =
                  evalLit (evalW assignW z []) M[c].l₁ ∧
                evalB (evalMatrixLitProg (.snd (.snd xW)) (.snd (.fst xW)) assignW 1) z [c] =
                  evalLit (evalW assignW z []) M[c].l₂ ∧
                evalB (evalMatrixLitProg (.snd (.snd xW)) (.snd (.fst xW)) assignW 2) z [c] =
                  evalLit (evalW assignW z []) M[c].l₃ := fun c hclt => by
              have hle := evalLit_decodeMatrix_getElem wUnary.length (evalW assignW z [])
                cntUnary.length bodyW c hcond.2 (by rwa [← hmatLen])
              rw [show M.getD c (mkUnit3 ⟨0, false⟩) = M[c] by
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hclt]] at hle
              have hbool : ∀ a b : Bool, ((a && b) || (!a && !b)) = (a == b) := by intro a b; cases a <;> cases b <;>
                rfl
              simp only [evalMatrixLitProg, evalB, evalB_or, evalB_bitAt, evalW, evalW_cons, PolyNatExpr.eval,
                List.getD_cons_zero, hxEnv c, haEnv c, fstWord, sndWord, hu, hu1, hu2, List.length_replicate,
                List.length_cons, hbool]
              rw [show (3 * c + 0) * (wUnary.length + 1) = c * (3 * (wUnary.length + 1)) by ring,
                show (3 * c + 1) * (wUnary.length + 1) = c * (3 * (wUnary.length + 1)) + (wUnary.length + 1) by ring,
                show (3 * c + 2) * (wUnary.length + 1) =
                  c * (3 * (wUnary.length + 1)) + 2 * (wUnary.length + 1) by ring]
              exact ⟨hle.1.symm, hle.2.1.symm, hle.2.2.symm⟩
            cases isCNF
            · simp only [evalDecodedMatrixProg, Bool.false_eq_true, ↓reduceIte, evalB, evalB_existsIdx, evalW,
                evalW_cons, PolyNatExpr.eval, List.length_cons, List.length_replicate, List.getD_cons_zero]
              rw [Bool.eq_iff_iff]
              simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, evalDNF3]
              refine ⟨fun ⟨c, _, hc, hcube⟩ => ?_, fun ⟨cl, hmem, hcube⟩ => ?_⟩
              · rw [hxEnv c] at hc; simp only [fstWord, sndWord, hu, hu2] at hc
                have hclt : c < M.length := by rw [hmatLen]; omega
                have hl := hlitEq c hclt
                exact ⟨M[c], List.getElem_mem hclt, by
                  simp only [evalCube3, Bool.and_eq_true]
                  exact ⟨⟨hl.1 ▸ hcube.1.1, hl.2.1 ▸ hcube.1.2⟩, hl.2.2 ▸ hcube.2⟩⟩
              · obtain ⟨c, hclt, rfl⟩ := List.mem_iff_getElem.mp hmem; have hl := hlitEq c hclt
                simp only [evalCube3, Bool.and_eq_true] at hcube
                exact ⟨c, by omega, by rw [hxEnv c]; simp only [fstWord, sndWord, hu, hu2]; omega,
                  ⟨⟨hl.1.symm ▸ hcube.1.1, hl.2.1.symm ▸ hcube.1.2⟩, hl.2.2.symm ▸ hcube.2⟩⟩
            · simp only [evalDecodedMatrixProg, ↓reduceIte, evalB, evalB_or, evalW, evalW_cons,
                PolyNatExpr.eval, List.length_cons, List.length_replicate, List.getD_cons_zero]
              rw [Bool.eq_iff_iff]
              simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
                decide_eq_false_iff_not, evalCNF3]
              refine ⟨fun hall cl hmem => ?_, fun hall c _ => ?_⟩
              · obtain ⟨c, hclt, rfl⟩ := List.mem_iff_getElem.mp hmem; have hl := hlitEq c hclt
                have h1 := hall c (by omega); rw [hxEnv c] at h1; simp only [fstWord, sndWord, hu, hu2] at h1
                simp only [evalClause3, Bool.or_eq_true]
                rcases h1 with hnot | ((h1 | h2) | h3) <;>
                  first | omega | exact Or.inl (Or.inl (hl.1 ▸ h1)) | exact Or.inl (Or.inr (hl.2.1 ▸ h2)) |
                    exact Or.inr (hl.2.2 ▸ h3)
              · rw [hxEnv c]; simp only [fstWord, sndWord, hu, hu2]
                by_cases hcc : c < cntUnary.length
                · right; have hclt : c < M.length := by rwa [hmatLen]
                  have h1 := hall _ (List.getElem_mem hclt); have hl := hlitEq c hclt
                  simp only [evalClause3, Bool.or_eq_true] at h1
                  rcases h1 with (h1 | h2) | h3 <;>
                    first | exact Or.inl (Or.inl (hl.1.symm ▸ h1)) | exact Or.inl (Or.inr (hl.2.1.symm ▸ h2)) |
                      exact Or.inr (hl.2.2.symm ▸ h3)
                · left; omega
        · simp at hdec
/-- Guards each of `m` remaining alternating blocks (`i = start .. start + m - 1`) to exact length
`blockLens i` according to block polarity, wrapping the inner matrix evaluator. -/
def guardQBFkBlocksProg (xW : WordProg) : (m : ℕ) → ℕ → Bool → BoolProg → BoolProg
  | 0, _, _, body => body
  | m + 1, idx, curEx, body =>
    let yProg := .snd (iterFstProg m .id); let targetLen := nthBlockLenProg idx (.fst (.fst xW))
    let eqLen := .and (.leLen yProg targetLen) (.leLen targetLen yProg)
    let inner := guardQBFkBlocksProg xW m (idx + 1) (!curEx) body
    if curEx then .and eqLen inner else .or (.not eqLen) inner
private theorem decodeBlockLens_bound : ∀ (k : ℕ) (w : Word) (lens : Fin k → ℕ),
      decodeBlockLens k w = some lens → ∀ i : Fin k, lens i ≤ w.length
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, w, lens, hdec, i => by
    simp only [decodeBlockLens] at hdec
    cases hu : unpairWord w with
    | none => simp [hu] at hdec
    | some p =>
      rcases p with ⟨u, rest⟩
      have hwlen := congrArg List.length (unpairWord_sound hu); rw [pairWord_length] at hwlen; simp only [hu] at hdec
      split at hdec
      · cases hd : decodeBlockLens k rest with
        | none => simp [hd] at hdec
        | some tl =>
          simp only [hd, Option.some.injEq] at hdec; subst hdec
          refine Fin.cases ?_ (fun j => ?_) i
          · simp only [Fin.cases_zero]; omega
          · have ih := decodeBlockLens_bound k rest tl hd j; simp only [Fin.cases_succ]; omega
      · cases hdec
private theorem decodeQBFk_bounds {k : ℕ} {w : Word} {φ : QBFkInst k} (hdec : decodeQBFk k w = some φ) :
    (∀ i : Fin k, φ.blockLens i ≤ w.length) ∧ φ.matrix.length ≤ w.length := by
  unfold decodeQBFk at hdec
  cases hu : unpairWord w with
  | none => simp [hu] at hdec
  | some p =>
    rcases p with ⟨hdr, bodyPair⟩
    have hwlen := congrArg List.length (unpairWord_sound hu); rw [pairWord_length] at hwlen; simp only [hu] at hdec
    cases hu1 : unpairWord hdr with
    | none => simp [hu1] at hdec
    | some p1 =>
      rcases p1 with ⟨blocksW, wUnary⟩
      cases hu2 : unpairWord bodyPair with
      | none => simp [hu1, hu2] at hdec
      | some p2 =>
        rcases p2 with ⟨cntUnary, bodyW⟩
        have h1len := congrArg List.length (unpairWord_sound hu1)
        have h2len := congrArg List.length (unpairWord_sound hu2); rw [pairWord_length] at h1len h2len
        simp only [hu1, hu2] at hdec
        split at hdec
        · cases hdb : decodeBlockLens k blocksW with
          | none => simp [hdb] at hdec
          | some lens =>
            simp only [hdb, Option.some.injEq] at hdec; subst hdec
            refine ⟨fun i => ?_, ?_⟩
            · have hb := decodeBlockLens_bound k blocksW lens hdb i; dsimp only; omega
            · rw [decodeMatrix_length]; omega
        · simp at hdec
private theorem nthBlockLen_of_decodeQBFk {k idx : ℕ} (hidx : idx < k) {x z : Word} {φ : QBFkInst k}
    (hdec : decodeQBFk k x = some φ) (hz : iterFstWord k z = x) :
    (evalW (nthBlockLenProg idx (.fst (.fst (iterFstProg k .id)))) z []).length = φ.blockLens ⟨idx, hidx⟩ := by
  have hx' : decodeQBFk k (evalW (iterFstProg k .id) z []) = some φ := by
    simpa [evalW_iterFstProg_local, evalW, hz] using hdec
  unfold decodeQBFk at hx'
  cases hu : unpairWord (evalW (iterFstProg k .id) z []) with
  | none => simp [hu] at hx'
  | some p =>
    rcases p with ⟨hdr, bodyPair⟩; simp only [hu] at hx'
    cases hu1 : unpairWord hdr with
    | none => simp [hu1] at hx'
    | some p1 =>
      rcases p1 with ⟨blocksW, wUnary⟩
      cases hu2 : unpairWord bodyPair with
      | none => simp [hu1, hu2] at hx'
      | some p2 =>
        simp only [hu1, hu2] at hx'
        split at hx'
        · cases hdb : decodeBlockLens k blocksW with
          | none => simp [hdb] at hx'
          | some lens =>
            simp only [hdb, Option.some.injEq] at hx'; subst hx'
            have hfb : evalW (.fst (.fst (iterFstProg k .id))) z [] = blocksW := by simp [evalW, fstWord, hu, hu1]
            exact evalW_nthBlockLenProg k ⟨idx, hidx⟩ (.fst (.fst (iterFstProg k .id))) z lens (by rwa [hfb])
        · simp at hx'
private theorem evalAltQuantAux_guardQBFk :
    ∀ (k m idx : ℕ) (hidx : idx + m = k) (curEx : Bool) (x : Word) (φ : QBFkInst k)
      (mat : Word → Bool) (body : BoolProg) (accPair accAssign : Word),
      decodeQBFk k x = some φ →
      (∀ z : Word, iterFstWord m z = accPair → iterFstWord k z = x ∧
        evalB body z [] = mat (accAssign ++ (evalW (concatWitnessesProg m .id) z []))) →
      (evalAltQuantAux x.length m curEx (fun _ => PolyBound.linear)
          (fun z => evalB (guardQBFkBlocksProg (iterFstProg k .id) m idx curEx body) z []) accPair ↔
        evalQBFBlocksProp m curEx (fun i => φ.blockLens ⟨idx + i.val, by omega⟩) mat accAssign)
  | k, 0, idx, hidx, _, x, φ, mat, body, accPair, accAssign, _, hbody => by
    simp only [evalAltQuantAux, guardQBFkBlocksProg, evalQBFBlocksProp]; have hb := (hbody accPair rfl).2
    simp only [concatWitnessesProg, evalW, List.append_nil] at hb; rw [hb]
  | k, m + 1, idx, hidx, curEx, x, φ, mat, body, accPair, accAssign, hdec, hbody => by
    have hidx0 : (⟨idx + (0 : Fin (m + 1)).val, by omega⟩ : Fin k) = ⟨idx, by omega⟩ := by ext; simp
    have htail : (fun i : Fin m => φ.blockLens ⟨idx + i.succ.val, by omega⟩) =
        (fun i : Fin m => φ.blockLens ⟨idx + 1 + i.val, by omega⟩) := by
      funext i; congr 1; ext; simp; omega
    have hih : ∀ y : Word,
        evalAltQuantAux x.length m (!curEx) (fun _ => PolyBound.linear)
          (fun z => evalB (guardQBFkBlocksProg (iterFstProg k .id) m (idx + 1) (!curEx) body) z [])
          (pairWord accPair y) ↔
        evalQBFBlocksProp m (!curEx) (fun i => φ.blockLens ⟨idx + 1 + i.val, by omega⟩) mat
          (accAssign ++ y) := fun y =>
      evalAltQuantAux_guardQBFk k m (idx + 1) (by omega) (!curEx) x φ mat body
        (pairWord accPair y) (accAssign ++ y) hdec fun z hz => by
          have hz' : iterFstWord (m + 1) z = accPair := by
            change fstWord (iterFstWord m z) = accPair; rw [hz, fstWord_pairWord]
          obtain ⟨hzx, hzb⟩ := hbody z hz'
          exact ⟨hzx, by rw [hzb, evalW_concatWitnessesProg_succ m .id z, evalW, hz,
            sndWord_pairWord, List.append_assoc]⟩
    have hbound := (decodeQBFk_bounds hdec).1 ⟨idx, by omega⟩
    have hchk : ∀ (y z : Word), iterFstWord m z = pairWord accPair y →
        evalB (.and (.leLen (.snd (iterFstProg m .id)) (nthBlockLenProg idx (.fst (.fst (iterFstProg k .id)))))
          (.leLen (nthBlockLenProg idx (.fst (.fst (iterFstProg k .id)))) (.snd (iterFstProg m .id)))) z [] =
          decide (y.length = φ.blockLens ⟨idx, by omega⟩) := fun y z hz => by
      have hz' : iterFstWord (m + 1) z = accPair := by change fstWord (iterFstWord m z) = accPair; rw [hz,
        fstWord_pairWord]
      have hlen := nthBlockLen_of_decodeQBFk (idx := idx) (by omega) hdec (hbody z hz').1
      simp only [evalB, evalW, evalW_iterFstProg_local, hz, sndWord_pairWord, hlen]
      rw [Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
    cases curEx
    · simp only [evalAltQuantAux, guardQBFkBlocksProg, Bool.false_eq_true, ↓reduceIte,
        evalQBFBlocksProp, PolyBound.eval_linear, hidx0, htail]
      have hinner : ∀ y : Word,
          evalAltQuantAux x.length m true (fun _ => PolyBound.linear)
            (fun z => evalB (.or (.not (.and (.leLen (.snd (iterFstProg m .id))
                (nthBlockLenProg idx (.fst (.fst (iterFstProg k .id)))))
                (.leLen (nthBlockLenProg idx (.fst (.fst (iterFstProg k .id)))) (.snd (iterFstProg m .id)))))
                (guardQBFkBlocksProg (iterFstProg k .id) m (idx + 1) true body)) z []) (pairWord accPair y) ↔
          (y.length = φ.blockLens ⟨idx, by omega⟩ → evalAltQuantAux x.length m true (fun _ => PolyBound.linear)
              (fun z => evalB (guardQBFkBlocksProg (iterFstProg k .id) m (idx + 1) true body) z []) (pairWord accPair
                y)) :=
        fun y => by
          rw [evalAltQuantAux_congr m true (fun _ => PolyBound.linear)
              (R₂ := fun z => (!decide (y.length = φ.blockLens ⟨idx, by omega⟩)) ||
                evalB (guardQBFkBlocksProg (iterFstProg k .id) m (idx + 1) true body) z []) (pairWord accPair y)
              (fun z hz => by simp only [evalB_or]; rw [evalB, hchk y z hz]), evalAltQuantAux_pull_imp]; simp
      exact ⟨fun hall y hyl => (hih y).mp ((hinner y).mp (hall y (by omega)) hyl),
        fun hall y _ => (hinner y).mpr fun hyl => (hih y).mpr (hall y hyl)⟩
    · simp only [evalAltQuantAux, guardQBFkBlocksProg, ↓reduceIte, evalQBFBlocksProp,
        PolyBound.eval_linear, hidx0, htail]
      have hinner : ∀ y : Word,
          evalAltQuantAux x.length m false (fun _ => PolyBound.linear)
            (fun z => evalB (.and (.and (.leLen (.snd (iterFstProg m .id))
                (nthBlockLenProg idx (.fst (.fst (iterFstProg k .id)))))
                (.leLen (nthBlockLenProg idx (.fst (.fst (iterFstProg k .id)))) (.snd (iterFstProg m .id))))
                (guardQBFkBlocksProg (iterFstProg k .id) m (idx + 1) false body)) z []) (pairWord accPair y) ↔
          (y.length = φ.blockLens ⟨idx, by omega⟩ ∧ evalAltQuantAux x.length m false (fun _ => PolyBound.linear)
              (fun z => evalB (guardQBFkBlocksProg (iterFstProg k .id) m (idx + 1) false body) z []) (pairWord accPair
                y)) :=
        fun y => by
          rw [evalAltQuantAux_congr m false (fun _ => PolyBound.linear)
              (R₂ := fun z => decide (y.length = φ.blockLens ⟨idx, by omega⟩) &&
                evalB (guardQBFkBlocksProg (iterFstProg k .id) m (idx + 1) false body) z []) (pairWord accPair y)
              (fun z hz => by rw [evalB, hchk y z hz]), evalAltQuantAux_pull_and]; simp
      exact ⟨fun ⟨y, _, hy⟩ => let ⟨hyl, hr⟩ := (hinner y).mp hy; ⟨y, hyl, (hih y).mp hr⟩,
        fun ⟨y, hyl, hr⟩ => ⟨y, by omega, (hinner y).mpr ⟨hyl, (hih y).mpr hr⟩⟩⟩
private theorem iterFstWord_length_le : ∀ (m : ℕ) (z : Word), (iterFstWord m z).length ≤ z.length
  | 0, _ => Nat.le_refl _
  | m + 1, z => Nat.le_trans (fstWord_length_le _) (iterFstWord_length_le m z)
private theorem qbfk_mem_level (k : ℕ) (startEx : Bool) :
    InQuantLevel k startEx (if startEx then QBFkLang k else coQBFkLang k) := by
  let xW : WordProg := iterFstProg k .id; let assignW : WordProg := concatWitnessesProg k .id
  let isCNF : Bool := if startEx then decide (k % 2 = 1) else decide (k % 2 ≠ 1)
  let matProg : BoolProg := evalDecodedMatrixProg isCNF xW assignW
  let bodyProg : BoolProg := guardQBFkBlocksProg xW k 0 startEx matProg
  let fullProg : BoolProg := .and (validQBFkHeaderProg k xW) bodyProg
  refine flat_to_inQuantLevel k startEx (fun _ => PolyBound.linear) ⟨fullProg⟩ _ fun x => ?_
  change (if startEx then QBFkLang k else coQBFkLang k) x = true ↔
    evalAltQuantAux x.length k startEx (fun _ => PolyBound.linear) (fun z => evalB fullProg z []) x
  rw [evalAltQuantAux_congr k startEx (fun _ => PolyBound.linear)
    (R₂ := fun z => (decodeQBFk k x).isSome && evalB bodyProg z []) x (fun z hz => by
      simp only [fullProg, evalB, evalB_validQBFkHeaderProg, xW, evalW_iterFstProg_local, evalW, hz])]
  rw [evalAltQuantAux_pull_and]
  have hmatBody : ∀ (φ : QBFkInst k), decodeQBFk k x = some φ →
      ∀ z : Word, iterFstWord k z = x → iterFstWord k z = x ∧ evalB matProg z [] =
          (if startEx then qbfkMatrixEval k φ.matrix else coQBFkMatrixEval k φ.matrix)
            ([] ++ evalW (concatWitnessesProg k .id) z []) := by
    intro φ hdec z hz; refine ⟨hz, ?_⟩
    have hdecZ : decodeQBFk k (evalW xW z []) = some φ := by simpa [xW, evalW_iterFstProg_local, evalW, hz] using hdec
    have hmatLe : φ.matrix.length ≤ z.length := by
      have h1 := (decodeQBFk_bounds hdec).2; have h2 := iterFstWord_length_le k z; rw [hz] at h2; omega
    have hxE : ∀ c : ℕ, evalW xW z [c] = evalW xW z [] := fun c => by simp [xW, evalW_iterFstProg_local, evalW]
    have haE : ∀ c : ℕ, evalW assignW z [c] = evalW assignW z [] := fun c =>
      evalW_concatWitnessesProg_indep k .id z [c] (fun _ => rfl)
    have hev := evalB_evalDecodedMatrixProg isCNF xW assignW z hxE haE hdecZ hmatLe
    simp only [matProg, List.nil_append]; rw [hev]
    cases startEx <;> unfold qbfkMatrixEval coQBFkMatrixEval <;>
      by_cases hodd : k % 2 = 1 <;> simp [isCNF, hodd, assignW]
  cases startEx
  · simp only [Bool.false_eq_true, ↓reduceIte, coQBFkLang]
    cases hdec : decodeQBFk k x with
    | none => simp
    | some φ =>
      simp only [Option.isSome_some, true_and, evalCoQBFk, evalQBFBlocksBool_eq_true_iff]
      have heq := evalAltQuantAux_guardQBFk k k 0 (by omega) false x φ
        (coQBFkMatrixEval k φ.matrix) matProg x [] hdec (by simpa using hmatBody φ hdec)
      have hfn : (fun i : Fin k => φ.blockLens ⟨0 + i.val, by omega⟩) = φ.blockLens := by funext i; congr 1; ext; simp
      rw [hfn] at heq; exact heq.symm
  · simp only [↓reduceIte, QBFkLang]
    cases hdec : decodeQBFk k x with
    | none => simp
    | some φ =>
      simp only [Option.isSome_some, true_and, evalQBFk, evalQBFBlocksBool_eq_true_iff]
      have heq := evalAltQuantAux_guardQBFk k k 0 (by omega) true x φ
        (qbfkMatrixEval k φ.matrix) matProg x [] hdec (by simpa using hmatBody φ hdec)
      have hfn : (fun i : Fin k => φ.blockLens ⟨0 + i.val, by omega⟩) = φ.blockLens := by funext i; congr 1; ext; simp
      rw [hfn] at heq; exact heq.symm
/-- **Exact Membership Theorem (`qbfk_mem_sigma`):** for every `k ≥ 1`, `QBF_k ∈ Σ_k^P`. -/
theorem qbfk_mem_sigma (k : ℕ) (_hk : 1 ≤ k) : InQuantSigma k (QBFkLang k) := qbfk_mem_level k true
/-- **Exact Membership Theorem (`coQBFk_mem_pi`):** for every `k ≥ 1`, `co-QBF_k ∈ Π_k^P`. -/
theorem coQBFk_mem_pi (k : ℕ) (_hk : 1 ≤ k) : InQuantPi k (coQBFkLang k) := qbfk_mem_level k false
/-- Gate template testing `isPairAt w k` for a buffer `src` at wire `cur + 2 * src.cap + 4`. -/
def tplIsPairAt (src : BufLayout) (k cur : PolyNatExpr) : GateTemplate :=
  let gLen : LeafGate :=
    .cond (.lt (.mul (.const 2) k) src.cap) (.wire (src.hasWire (.mul (.const 2) k))) (.const false)
  let gZero : LeafGate :=
    .cond (.lt k src.cap) (.not (src.bitWire k)) (.const true)
  let gAll := tplFold false src.cap (.const 1)
    (.leaf (.cond (.lt (.loopVar 0) (k.shift 1)) (.wire ((src.shift 1).bitWire (.loopVar 0)))
      (.const true))) (.add cur (.const 2))
  let allOut := .add (.add cur (.const 2)) (.mul src.cap (.const 2))
  .seq (.seq (.seq (.seq (.leaf gLen) (.leaf gZero)) gAll) (.leaf (.and cur (.add cur (.const 1)))))
    (.leaf (.and (.add allOut (.const 1)) allOut))
private theorem eval_tplIsPairAt {numY : ℕ} {src : BufLayout} {k cur : PolyNatExpr} {x y acc w : Word} {env : List ℕ}
    (hCap : noLoopVarsExpr src.cap) (hacc : acc.length = cur.eval x.length env)
    (hbuf : BufRepresents src x.length env acc w) :
    (tplIsPairAt src k cur).SizeValid ∧ noLoopVarsExpr (tplIsPairAt src k cur).size ∧
    (tplIsPairAt src k cur).size.eval x.length env = 2 * src.cap.eval x.length env + 5 ∧
    GatesWf numY acc.length ((tplIsPairAt src k cur).instantiate x env) ∧
    (evalGatesAux y acc ((tplIsPairAt src k cur).instantiate x env)).getD
      (acc.length + 2 * src.cap.eval x.length env + 4) false =
      (decide (2 * k.eval x.length env + 1 ≤ w.length) && !(w.getD (k.eval x.length env) false) &&
        (List.range (k.eval x.length env)).all fun j => w.getD j false) := by
  set L := src.cap.eval x.length env; set kv := k.eval x.length env; set b := src.base.eval x.length env
  rcases hbuf with ⟨hwL, hbl, hhas, hbit⟩
  let gLen : LeafGate := .cond (.lt (.mul (.const 2) k) src.cap) (.wire (src.hasWire (.mul (.const 2) k))) (.const
    false)
  let gZero : LeafGate := .cond (.lt k src.cap) (.not (src.bitWire k)) (.const true)
  have hwf0 : (gLen.instantiate x env).wf numY acc.length := by
    simp only [gLen, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, BufLayout.hasWire]
    split_ifs with hlt
    · have := of_decide_eq_true hlt; simp [Gate.wf]; omega
    · trivial
  have hwf1 : (gZero.instantiate x env).wf numY (acc.length + 1) := by
    simp only [gZero, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, BufLayout.bitWire]
    split_ifs with hlt
    · have := of_decide_eq_true hlt; simp [Gate.wf]; omega
    · trivial
  let v0 := evalGate y acc (gLen.instantiate x env); let v1 := evalGate y (acc ++ [v0]) (gZero.instantiate x env)
  let acc2 := acc ++ [v0, v1]
  have hv0 : v0 = decide (2 * kv + 1 ≤ w.length) := by
    simp only [v0, gLen, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, BufLayout.hasWire]
    change evalGate y acc (if decide (2 * kv < L) = true then Gate.wire (b + 2 * kv) else Gate.const false) = _
    by_cases hlt : 2 * kv < L
    · simp only [hlt, decide_true, ↓reduceIte, evalGate]; rw [hhas (2 * kv) hlt, Bool.eq_iff_iff]; simp; omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, evalGate]; rw [Bool.eq_iff_iff]; simp; omega
  have hv1 : v1 = !(w.getD kv false) := by
    simp only [v1, gZero, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, BufLayout.bitWire]
    change evalGate y (acc ++ [v0]) (if decide (kv < L) = true then Gate.not (b + L + kv) else Gate.const true) = _
    by_cases hlt : kv < L
    · simp only [hlt, decide_true, ↓reduceIte, evalGate]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : b + L + kv < acc.length),
        ← List.getD_eq_getElem?_getD, hbit kv hlt]
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, evalGate]
      rw [show w.getD kv false = false by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ kv)]]; rfl
  let gAll := tplFold false src.cap (.const 1)
    (.leaf (.cond (.lt (.loopVar 0) (k.shift 1)) (.wire ((src.shift 1).bitWire (.loopVar 0))) (.const true)))
    (.add cur (.const 2))
  obtain ⟨hvFold, hwfFold, hvalFold⟩ := eval_tplFold (numY := numY) (isOr := false) (bound := src.cap)
    (bodySize := .const 1)
    (body := .leaf (.cond (.lt (.loopVar 0) (k.shift 1)) (.wire ((src.shift 1).bitWire (.loopVar 0))) (.const true)))
    (cur := .add cur (.const 2)) (x := x) (y := y) (acc := acc2) (env := env) (by simp [acc2, hacc, PolyNatExpr.eval])
    trivial (fun _ _ _ => rfl) (by simp [PolyNatExpr.eval]) (fun j => if j < kv then w.getD j false else true)
    (fun j hj acc_j hlen_j hpre => by
      have haccjLe : acc.length ≤ acc_j.length := by rw [hlen_j]; simp only [PolyNatExpr.eval]; omega
      refine ⟨by
          simp only [GateTemplate.instantiate, GatesWf, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval,
            PolyNatExpr.eval_shift_one, List.getD_cons_zero, BufLayout.bitWire, BufLayout.shift]
          exact ⟨by split_ifs <;> first | (simp only [Gate.wf]; omega) | trivial, trivial⟩, ?_⟩
      simp only [GateTemplate.instantiate, evalGatesAux_singleton, LeafGate.instantiate, PolyNatBool.eval,
        PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero, BufLayout.bitWire, BufLayout.shift,
        Nat.add_sub_cancel, getD_append_singleton_last]
      change evalGate y acc_j (if decide (j < kv) = true then Gate.wire (b + L + j) else Gate.const true) = _
      by_cases hjk : j < kv
      · simp only [hjk, decide_true, ↓reduceIte, evalGate]
        rw [hpre _ (by simp [acc2]; omega), List.getD_eq_getElem?_getD,
          List.getElem?_append_left (by omega : b + L + j < acc.length), ← List.getD_eq_getElem?_getD, hbit j hj]
      · simp only [hjk, decide_false, Bool.false_eq_true, ↓reduceIte, evalGate])
  let zAll := evalGatesAux y acc2 (gAll.instantiate x env)
  have hzAllLen : zAll.length = acc.length + 2 * L + 3 := by
    rw [evalGatesAux_length, gAll.instantiate_length hvFold]
    simp [gAll, tplFold, GateTemplate.size, PolyNatExpr.eval, acc2, L]; omega
  refine ⟨⟨⟨⟨⟨trivial, trivial⟩, hvFold⟩, trivial⟩, trivial⟩,
    ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, ⟨hCap, ⟨trivial, trivial⟩⟩⟩⟩, trivial⟩, trivial⟩,
    by simp [tplIsPairAt, tplFold, GateTemplate.size, PolyNatExpr.eval, L]; omega, ?_, ?_⟩
  · simp only [tplIsPairAt, GateTemplate.instantiate, gatesWf_append, GatesWf, List.length_append,
      List.length_singleton, LeafGate.instantiate, Gate.wf, PolyNatExpr.eval, ← hacc]
    rw [gAll.instantiate_length hvFold,
      show gAll.size.eval x.length env = 1 + L * 2 by simp [gAll, tplFold, GateTemplate.size, PolyNatExpr.eval, L]]
    exact ⟨⟨⟨⟨⟨hwf0, trivial⟩, ⟨hwf1, trivial⟩⟩, by simpa [acc2] using hwfFold⟩, ⟨by omega, by omega⟩, trivial⟩,
      ⟨by omega, by omega⟩, trivial⟩
  · simp only [tplIsPairAt, GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton]
    have ha2 : acc ++ [v0] ++ [v1] = acc2 := by simp [acc2]
    change (evalGatesAux y (evalGatesAux y (acc ++ [v0] ++ [v1]) (gAll.instantiate x env))
      [((LeafGate.and cur (.add cur (.const 1))).instantiate x env)] ++ _).getD _ false = _
    rw [ha2]
    change (evalGatesAux y zAll [Gate.and (cur.eval x.length env) (cur.eval x.length env + 1)] ++
      [evalGate y (evalGatesAux y zAll [Gate.and (cur.eval x.length env) (cur.eval x.length env + 1)])
        (Gate.and (cur.eval x.length env + 2 + L * 2 + 1) (cur.eval x.length env + 2 + L * 2))]).getD
        (acc.length + 2 * L + 4) false = _
    rw [show evalGatesAux y zAll [Gate.and (cur.eval x.length env) (cur.eval x.length env + 1)] = zAll ++ [v0 && v1] by
        rw [evalGatesAux_singleton, evalGate, ← hacc, evalGatesAux_getD_prefix y acc2 _ (by simp [acc2]),
          evalGatesAux_getD_prefix y acc2 _ (by simp [acc2])]; simp [acc2, List.getD_eq_getElem?_getD],
      show acc.length + 2 * L + 4 = (zAll ++ [v0 && v1]).length by simp [hzAllLen], getD_append_singleton_last,
      evalGate, show cur.eval x.length env + 2 + L * 2 + 1 = zAll.length by omega,
      show cur.eval x.length env + 2 + L * 2 = acc.length + 2 + 2 * L by omega, getD_append_singleton_last,
      show (zAll ++ [v0 && v1]).getD (acc.length + 2 + 2 * L) false = zAll.getD (acc.length + 2 + 2 * L) false by
        simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : acc.length + 2 + 2 * L < zAll.length)],
      show zAll.getD (acc.length + 2 + 2 * L) false = (List.range L).all fun j => if j < kv then w.getD j false
        else true
        by simpa [zAll, acc2, PolyNatExpr.eval, Nat.mul_comm] using hvalFold, hv0, hv1, Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, fun j hj => by simpa [hj] using h3 j (by omega)⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, fun j hj => by split_ifs with hjk; exact h3 j hjk; rfl⟩⟩
/-- Folds `⋁_{k < src.cap} (isPairAt src k ∧ extra(k))` (shared by `fst`, `snd`, and `isPair`). -/
def tplFoldPairAt (src : BufLayout) (extra : LeafGate) (cur : PolyNatExpr) : GateTemplate :=
  let pairSz : PolyNatExpr := .add (.mul (.const 2) src.cap) (.const 5)
  let bodySz : PolyNatExpr := .add pairSz (.const 2)
  let bCur : PolyNatExpr :=
    .add (.add (cur.shift 1) (.const 1)) (.mul (.loopVar 0) (.add (bodySz.shift 1) (.const 1)))
  let body : GateTemplate :=
    .seq (.seq (tplIsPairAt (src.shift 1) (.loopVar 0) bCur) (.leaf extra))
      (.leaf (.and (.sub (.add bCur (pairSz.shift 1)) (.const 1)) (.add bCur (pairSz.shift 1))))
  tplFold true src.cap bodySz body cur
private theorem eval_tplFoldPairAt {numY : ℕ} {src : BufLayout} {extra : LeafGate}
    {cur : PolyNatExpr} {x y acc w : Word} {env : List ℕ} (val : ℕ → Bool)
    (hCap : noLoopVarsExpr src.cap) (hacc : acc.length = cur.eval x.length env)
    (hbuf : BufRepresents src x.length env acc w)
    (hex : ∀ k < src.cap.eval x.length env, ∀ z : Word, acc.length ≤ z.length →
      (∀ j < acc.length, z.getD j false = acc.getD j false) →
      (extra.instantiate x (k :: env)).wf numY z.length ∧ evalGate y z (extra.instantiate x (k :: env)) = val k) :
    (tplFoldPairAt src extra cur).SizeValid ∧ noLoopVarsExpr (tplFoldPairAt src extra cur).size ∧
    (tplFoldPairAt src extra cur).size.eval x.length env =
      1 + src.cap.eval x.length env * (2 * src.cap.eval x.length env + 8) ∧
    GatesWf numY acc.length ((tplFoldPairAt src extra cur).instantiate x env) ∧
    (evalGatesAux y acc ((tplFoldPairAt src extra cur).instantiate x env)).getD
      (acc.length + src.cap.eval x.length env * (2 * src.cap.eval x.length env + 8)) false =
      (List.range (src.cap.eval x.length env)).any fun k =>
        decide (2 * k + 1 ≤ w.length) && !(w.getD k false) && ((List.range k).all fun j => w.getD j false) && val k :=
          by
  set L := src.cap.eval x.length env; let pairSz : PolyNatExpr := .add (.mul (.const 2) src.cap) (.const 5)
  let bodySz : PolyNatExpr := .add pairSz (.const 2)
  let bCur : PolyNatExpr := .add (.add (cur.shift 1) (.const 1)) (.mul (.loopVar 0) (.add (bodySz.shift 1) (.const 1)))
  let body : GateTemplate := .seq (.seq (tplIsPairAt (src.shift 1) (.loopVar 0) bCur) (.leaf extra))
      (.leaf (.and (.sub (.add bCur (pairSz.shift 1)) (.const 1)) (.add bCur (pairSz.shift 1))))
  have hbodyV : body.SizeValid :=
    ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, ⟨⟨trivial, trivial⟩, fun _ _ _ => rfl⟩⟩⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩
  have hbodySz : ∀ (n i : ℕ) (e : List ℕ), body.size.eval n (i :: e) = bodySz.eval n e := fun n i e => by
    simp only [body, bodySz, pairSz, tplIsPairAt, tplFold, GateTemplate.size, BufLayout.shift,
      PolyNatExpr.eval, PolyNatExpr.eval_shift_one]; omega
  have hfold := eval_tplFold (numY := numY) (isOr := true) (bound := src.cap) (bodySize := bodySz)
    (body := body) (cur := cur) (x := x) (y := y) (acc := acc) (env := env) hacc hbodyV hbodySz
    (by simp [bodySz, pairSz, PolyNatExpr.eval])
    (fun k => decide (2 * k + 1 ≤ w.length) && !(w.getD k false) &&
      ((List.range k).all fun j => w.getD j false) && val k)
    (fun k hk acc_k hlen_k hpre => by
      have hbCur : acc_k.length = bCur.eval x.length (k :: env) := by
        simpa [bCur, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_k
      obtain ⟨hvP, _, hszP, hwfP, hvalP⟩ := eval_tplIsPairAt (numY := numY) (src := src.shift 1)
        (k := .loopVar 0) (cur := bCur) (x := x) (y := y) (acc := acc_k) (w := w) (env := k :: env)
        (noLoopVarsExpr_shift hCap 1) hbCur (hbuf.shift_of_prefix (i := k) (by omega) hpre)
      have hlenP : ((tplIsPairAt (src.shift 1) (.loopVar 0) bCur).instantiate x (k :: env)).length = 2 * L + 5 := by
        rw [GateTemplate.instantiate_length _ hvP, hszP]; simp [BufLayout.shift, L]
      let zP := evalGatesAux y acc_k ((tplIsPairAt (src.shift 1) (.loopVar 0) bCur).instantiate x (k :: env))
      have hzPLen : zP.length = acc_k.length + (2 * L + 5) := by rw [evalGatesAux_length, hlenP]
      obtain ⟨hexWf, hexVal⟩ := hex k hk zP (by omega) (fun j hj => by
        rw [evalGatesAux_getD_prefix y acc_k _ (by omega)]; exact hpre j hj)
      have hpairEval : (pairSz.shift 1).eval x.length (k :: env) = 2 * L + 5 := by simp [pairSz, PolyNatExpr.eval, L]
      refine ⟨?_, ?_⟩
      · simp only [body, GateTemplate.instantiate, gatesWf_append, GatesWf, LeafGate.instantiate,
          Gate.wf, PolyNatExpr.eval, List.length_append, List.length_singleton, hlenP, ← hbCur, hpairEval]
        exact ⟨⟨hwfP, by simpa [hzPLen, Gate.wf] using hexWf, trivial⟩, ⟨by omega, by omega⟩, trivial⟩
      · simp only [body, GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton,
          LeafGate.instantiate, PolyNatExpr.eval, ← hbCur, hpairEval]
        change (evalGatesAux y (zP ++ [evalGate y zP (extra.instantiate x (k :: env))])
          [Gate.and (acc_k.length + (2 * L + 5) - 1) (acc_k.length + (2 * L + 5))]).getD
            (acc_k.length + (2 * L + 5 + 2) - 1) false = _
        rw [hexVal, evalGatesAux_singleton, show acc_k.length + (2 * L + 5 + 2) - 1 = (zP ++ [val k]).length by
            simp [hzPLen]; omega, getD_append_singleton_last, evalGate,
          show (zP ++ [val k]).getD (acc_k.length + (2 * L + 5) - 1) false = zP.getD (acc_k.length + 2 * L + 4) false by
            rw [show acc_k.length + (2 * L + 5) - 1 = acc_k.length + 2 * L + 4 by omega]
            simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : acc_k.length + 2 * L + 4 <
              zP.length)],
          show acc_k.length + (2 * L + 5) = zP.length from hzPLen.symm, getD_append_singleton_last]
        simpa [zP, BufLayout.shift, PolyNatExpr.eval, List.getD_cons_zero, L] using congrArg (· && val k) hvalP)
  exact ⟨hfold.1, ⟨trivial, ⟨hCap, ⟨⟨⟨⟨trivial, hCap⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩,
    by simp [tplFoldPairAt, tplFold, GateTemplate.size, PolyNatExpr.eval, L], hfold.2.1,
    by have h := hfold.2.2; simp only [↓reduceIte, bodySz, pairSz, PolyNatExpr.eval] at h; simpa [tplFoldPairAt, L]
      using h⟩

private def cwAppendStep (r₁ r₂ : GateTemplate × BufLayout) (cur : PolyNatExpr) : GateTemplate × BufLayout :=
  let cur₂ := PolyNatExpr.add (.add cur r₁.1.size) r₂.1.size; let cap := PolyNatExpr.add r₁.2.cap r₂.2.cap
  let swSz := PolyNatExpr.add (.const 1) (.mul (.add r₁.2.cap (.const 1)) (.const 7))
  let hasLeaf : LeafGate := .cond (.lt (.loopVar 1) (.loopVar 0)) (.const true)
    (.cond (.lt (.sub (.loopVar 1) (.loopVar 0)) (r₂.2.cap.shift 2))
      (.wire ((r₂.2.shift 2).hasWire (.sub (.loopVar 1) (.loopVar 0)))) (.const false))
  let bitLeaf : LeafGate := .cond (.lt (.loopVar 1) (.loopVar 0))
    (.cond (.lt (.loopVar 1) (r₁.2.cap.shift 2)) (.wire ((r₁.2.shift 2).bitWire (.loopVar 1))) (.const false))
    (.cond (.lt (.sub (.loopVar 1) (.loopVar 0)) (r₂.2.cap.shift 2))
      (.wire ((r₂.2.shift 2).bitWire (.sub (.loopVar 1) (.loopVar 0)))) (.const false))
  let rb := tplBuildBuf cap swSz swSz
    (tplSwitchLen (r₁.2.shift 1) hasLeaf (.add (cur₂.shift 1) (.mul (.loopVar 0) (swSz.shift 1))))
    (tplSwitchLen (r₁.2.shift 1) bitLeaf (.add (.add (cur₂.shift 1) (.mul (cap.shift 1) (swSz.shift 1)))
      (.mul (.loopVar 0) (swSz.shift 1)))) cur₂
  (.seq (.seq r₁.1 r₂.1) rb.1, rb.2)
private def cwFstStep (re : GateTemplate × BufLayout) (cur : PolyNatExpr) : GateTemplate × BufLayout :=
  let cur₁ := PolyNatExpr.add cur re.1.size
  let fSz := PolyNatExpr.add (.const 1)
    (.mul re.2.cap (.add (.add (.add (.mul (.const 2) re.2.cap) (.const 5)) (.const 2)) (.const 1)))
  let idxF : PolyNatExpr := .add (.add (.loopVar 0) (.const 1)) (.loopVar 1)
  let rb := tplBuildBuf re.2.cap fSz fSz
    (tplFoldPairAt (re.2.shift 1) (.cond (.lt (.loopVar 1) (.loopVar 0)) (.const true) (.const false))
      (.add (cur₁.shift 1) (.mul (.loopVar 0) (fSz.shift 1))))
    (tplFoldPairAt (re.2.shift 1) (.cond (.and (.lt (.loopVar 1) (.loopVar 0)) (.lt idxF (re.2.cap.shift 2)))
      (.wire ((re.2.shift 2).bitWire idxF)) (.const false))
      (.add (.add (cur₁.shift 1) (.mul (re.2.cap.shift 1) (fSz.shift 1))) (.mul (.loopVar 0) (fSz.shift 1)))) cur₁
  (.seq re.1 rb.1, rb.2)
private def cwSndStep (re : GateTemplate × BufLayout) (cur : PolyNatExpr) : GateTemplate × BufLayout :=
  let cur₁ := PolyNatExpr.add cur re.1.size
  let fSz := PolyNatExpr.add (.const 1)
    (.mul re.2.cap (.add (.add (.add (.mul (.const 2) re.2.cap) (.const 5)) (.const 2)) (.const 1)))
  let idxS : PolyNatExpr := .add (.add (.mul (.const 2) (.loopVar 0)) (.const 1)) (.loopVar 1)
  let rb := tplBuildBuf re.2.cap fSz fSz
    (tplFoldPairAt (re.2.shift 1)
      (.cond (.lt idxS (re.2.cap.shift 2)) (.wire ((re.2.shift 2).hasWire idxS)) (.const false))
      (.add (cur₁.shift 1) (.mul (.loopVar 0) (fSz.shift 1))))
    (tplFoldPairAt (re.2.shift 1)
      (.cond (.lt idxS (re.2.cap.shift 2)) (.wire ((re.2.shift 2).bitWire idxS)) (.const false))
      (.add (.add (cur₁.shift 1) (.mul (re.2.cap.shift 1) (fSz.shift 1))) (.mul (.loopVar 0) (fSz.shift 1)))) cur₁
  (.seq re.1 rb.1, rb.2)
private def cwSliceStep (rw_ rs rl : GateTemplate × BufLayout) (cur : PolyNatExpr) : GateTemplate × BufLayout :=
  let cur₃ := PolyNatExpr.add (.add (.add cur rw_.1.size) rs.1.size) rl.1.size
  let swSz := PolyNatExpr.add (.const 1) (.mul (.add rs.2.cap (.const 1)) (.const 7))
  let stSz := PolyNatExpr.add swSz (.const 2)
  let cH := PolyNatExpr.add (cur₃.shift 1) (.mul (.loopVar 0) (stSz.shift 1))
  let cB := PolyNatExpr.add (.add (cur₃.shift 1) (.mul (rw_.2.cap.shift 1) (stSz.shift 1)))
    (.mul (.loopVar 0) (stSz.shift 1))
  let inL : LeafGate := .cond (.lt (.loopVar 0) (rl.2.cap.shift 1))
    (.wire ((rl.2.shift 1).hasWire (.loopVar 0))) (.const false)
  let rb := tplBuildBuf rw_.2.cap stSz stSz
    (.seq (.seq (tplSwitchLen (rs.2.shift 1) (.cond (.lt (.add (.loopVar 1) (.loopVar 0)) (rw_.2.cap.shift 2))
      (.wire ((rw_.2.shift 2).hasWire (.add (.loopVar 1) (.loopVar 0)))) (.const false)) cH) (.leaf inL))
      (.leaf (.and (.sub (.add cH (swSz.shift 1)) (.const 1)) (.add cH (swSz.shift 1)))))
    (.seq (.seq (tplSwitchLen (rs.2.shift 1) (.cond (.lt (.add (.loopVar 1) (.loopVar 0)) (rw_.2.cap.shift 2))
      (.wire ((rw_.2.shift 2).bitWire (.add (.loopVar 1) (.loopVar 0)))) (.const false)) cB) (.leaf inL))
      (.leaf (.and (.sub (.add cB (swSz.shift 1)) (.const 1)) (.add cB (swSz.shift 1))))) cur₃
  (.seq (.seq (.seq rw_.1 rs.1) rl.1) rb.1, rb.2)
private def cwUnpadStep (rw_ : GateTemplate × BufLayout) (cur : PolyNatExpr) : GateTemplate × BufLayout :=
  let cur₁ := PolyNatExpr.add cur rw_.1.size
  let hSz := PolyNatExpr.add (.const 1) (.mul rw_.2.cap (.const 2)); let bSz := PolyNatExpr.add hSz (.const 2)
  let cH := PolyNatExpr.add (cur₁.shift 1) (.mul (.loopVar 0) (hSz.shift 1))
  let cB := PolyNatExpr.add (.add (cur₁.shift 1) (.mul (rw_.2.cap.shift 1) (hSz.shift 1)))
    (.mul (.loopVar 0) (bSz.shift 1))
  let fB := fun cE => tplFold true (rw_.2.cap.shift 1) (.const 1)
    (.leaf (.cond (.lt (.loopVar 1) (.loopVar 0)) (.wire ((rw_.2.shift 2).bitWire (.loopVar 0))) (.const false))) cE
  let rb := tplBuildBuf rw_.2.cap hSz bSz (fB cH)
    (.seq (.seq (fB cB) (.leaf (.wire ((rw_.2.shift 1).bitWire (.loopVar 0)))))
      (.leaf (.and (.sub (.add cB (hSz.shift 1)) (.const 1)) (.add cB (hSz.shift 1))))) cur₁
  (.seq rw_.1 rb.1, rb.2)
private def cwMulUnaryStep (ra rb : GateTemplate × BufLayout) (cur : PolyNatExpr) : GateTemplate × BufLayout :=
  let cur₂ := PolyNatExpr.add (.add cur ra.1.size) rb.1.size; let cap := PolyNatExpr.mul ra.2.cap rb.2.cap
  let swSz := PolyNatExpr.add (.const 1) (.mul (.add ra.2.cap (.const 1)) (.const 7))
  let leaf : LeafGate := .cond (.and (.lt (.const 0) (.loopVar 0))
    (.lt (.div (.loopVar 1) (.loopVar 0)) (rb.2.cap.shift 2)))
    (.wire ((rb.2.shift 2).hasWire (.div (.loopVar 1) (.loopVar 0)))) (.const false)
  let out := tplBuildBuf cap swSz swSz
    (tplSwitchLen (ra.2.shift 1) leaf (.add (cur₂.shift 1) (.mul (.loopVar 0) (swSz.shift 1))))
    (tplSwitchLen (ra.2.shift 1) leaf (.add (.add (cur₂.shift 1) (.mul (cap.shift 1) (swSz.shift 1)))
      (.mul (.loopVar 0) (swSz.shift 1)))) cur₂
  (.seq (.seq ra.1 rb.1) out.1, out.2)
private def cwIteStep (tc : GateTemplate) (rt rf : GateTemplate × BufLayout) (cur : PolyNatExpr) :
    GateTemplate × BufLayout :=
  let cW := PolyNatExpr.sub (.add cur tc.size) (.const 1)
  let cur₃ := PolyNatExpr.add (.add (.add cur tc.size) rt.1.size) rf.1.size
  let cap := PolyNatExpr.add rt.2.cap rf.2.cap
  let out := tplBuildBuf cap (.const 6) (.const 6)
    (tplLeafMux (cW.shift 1)
      (.cond (.lt (.loopVar 0) (rt.2.cap.shift 1)) (.wire ((rt.2.shift 1).hasWire (.loopVar 0))) (.const false))
      (.cond (.lt (.loopVar 0) (rf.2.cap.shift 1)) (.wire ((rf.2.shift 1).hasWire (.loopVar 0))) (.const false))
      (.add (cur₃.shift 1) (.mul (.loopVar 0) (.const 6))))
    (tplLeafMux (cW.shift 1)
      (.cond (.lt (.loopVar 0) (rt.2.cap.shift 1)) (.wire ((rt.2.shift 1).bitWire (.loopVar 0))) (.const false))
      (.cond (.lt (.loopVar 0) (rf.2.cap.shift 1)) (.wire ((rf.2.shift 1).bitWire (.loopVar 0))) (.const false))
      (.add (.add (cur₃.shift 1) (.mul (cap.shift 1) (.const 6))) (.mul (.loopVar 0) (.const 6)))) cur₃
  (.seq (.seq (.seq tc rt.1) rf.1) out.1, out.2)
private def cbEqWordStep (ru rv : GateTemplate × BufLayout) (cur : PolyNatExpr) : GateTemplate :=
  let cur₂ := PolyNatExpr.add (.add cur ru.1.size) rv.1.size; let cap := PolyNatExpr.add ru.2.cap rv.2.cap
  let bCur := PolyNatExpr.add (.add (cur₂.shift 1) (.const 1)) (.mul (.loopVar 0) (.const 16))
  let hIff := tplLeafIff
    (.cond (.lt (.loopVar 0) (ru.2.cap.shift 1)) (.wire ((ru.2.shift 1).hasWire (.loopVar 0))) (.const false))
    (.cond (.lt (.loopVar 0) (rv.2.cap.shift 1)) (.wire ((rv.2.shift 1).hasWire (.loopVar 0))) (.const false)) bCur
  let bIff := tplLeafIff
    (.cond (.lt (.loopVar 0) (ru.2.cap.shift 1)) (.wire ((ru.2.shift 1).bitWire (.loopVar 0))) (.const false))
    (.cond (.lt (.loopVar 0) (rv.2.cap.shift 1)) (.wire ((rv.2.shift 1).bitWire (.loopVar 0))) (.const false))
    (.add bCur (.const 7))
  .seq (.seq ru.1 rv.1) (tplFold false cap (.const 15)
    (.seq (.seq hIff bIff) (.leaf (.and (.add bCur (.const 6)) (.add bCur (.const 13))))) cur₂)
private def cbLeLenStep (ru rv : GateTemplate × BufLayout) (cur : PolyNatExpr) : GateTemplate :=
  let cur₂ := PolyNatExpr.add (.add cur ru.1.size) rv.1.size
  let bCur := PolyNatExpr.add (.add (cur₂.shift 1) (.const 1)) (.mul (.loopVar 0) (.const 4))
  .seq (.seq ru.1 rv.1) (tplFold false ru.2.cap (.const 3)
    (.seq (.seq (.leaf (.not ((ru.2.shift 1).hasWire (.loopVar 0))))
      (.leaf (.cond (.lt (.loopVar 0) (rv.2.cap.shift 1))
        (.wire ((rv.2.shift 1).hasWire (.loopVar 0))) (.const false))))
      (.leaf (.or bCur (.add bCur (.const 1))))) cur₂)
private def cbBitAtBinStep (rw_ ri : GateTemplate × BufLayout) (cur : PolyNatExpr) : GateTemplate :=
  let cur₂ := PolyNatExpr.add (.add cur rw_.1.size) ri.1.size
  let inSz := PolyNatExpr.add (.const 1) (.mul ri.2.cap (.const 8)); let bSz := PolyNatExpr.add inSz (.const 2)
  let bCur := PolyNatExpr.add (.add (cur₂.shift 1) (.const 1)) (.mul (.loopVar 0) (.add (bSz.shift 1) (.const 1)))
  let rCur := PolyNatExpr.add (.add (bCur.shift 1) (.const 1)) (.mul (.loopVar 0) (.const 8))
  let inner := tplFold false (ri.2.cap.shift 1) (.const 7)
    (tplLeafIff (.wire ((ri.2.shift 2).bitWire (.loopVar 0)))
      (.cond (.testBit (.loopVar 1) (.loopVar 0)) (.const true) (.const false)) rCur) bCur
  let szBit : LeafGate := .cond (.not (.lt (ri.2.cap.shift 1) (.bitLen (.loopVar 0))))
    (.wire ((rw_.2.shift 1).bitWire (.loopVar 0))) (.const false)
  .seq (.seq rw_.1 ri.1) (tplFold true rw_.2.cap bSz
    (.seq (.seq inner (.leaf szBit))
      (.leaf (.and (.sub (.add bCur (inSz.shift 1)) (.const 1)) (.add bCur (inSz.shift 1))))) cur₂)

mutual
  /-- Uniformly compiles any `WordProg` into a polynomial-size `GateTemplate` + output `BufLayout`. -/
  def compileW (d : Option ℕ) (p : WordProg) (inBuf : BufLayout) (envB cur : PolyNatExpr) :
      GateTemplate × BufLayout :=
    match p with
    | .id => (.empty, inBuf)
    | .const w => tplConstWord w cur
    | .append e₁ e₂ =>
      let r₁ := compileW d e₁ inBuf envB cur
      cwAppendStep r₁ (compileW d e₂ inBuf envB (.add cur r₁.1.size)) cur
    | .fst e => cwFstStep (compileW d e inBuf envB cur) cur
    | .snd e => cwSndStep (compileW d e inBuf envB cur) cur
    | .slice w s l =>
      let rw := compileW d w inBuf envB cur
      let rs := compileW d s inBuf envB (.add cur rw.1.size)
      cwSliceStep rw rs (compileW d l inBuf envB (.add (.add cur rw.1.size) rs.1.size)) cur
    | .unpad w => cwUnpadStep (compileW d w inBuf envB cur) cur
    | .unaryExpr e =>
      let ec := clampExpr d e; let cap := polyBoundToExpr e.polyBound (.add inBuf.cap envB)
      let swSz := PolyNatExpr.add (.const 1) (.mul (.add inBuf.cap (.const 1)) (.const 7))
      tplBuildBuf cap swSz swSz
        (tplEvalNatPred (inBuf.shift 1) (.lt (.loopVar 0) (ec.shift 1))
          (.add (cur.shift 1) (.mul (.loopVar 0) (swSz.shift 1))))
        (tplEvalNatPred (inBuf.shift 1) (.lt (.loopVar 0) (ec.shift 1))
          (.add (.add (cur.shift 1) (.mul (cap.shift 1) (swSz.shift 1))) (.mul (.loopVar 0) (swSz.shift 1)))) cur
    | .natBits W v =>
      let Wc := clampExpr d W; let vc := clampExpr d v; let cap := polyBoundToExpr W.polyBound (.add inBuf.cap envB)
      let swSz := PolyNatExpr.add (.const 1) (.mul (.add inBuf.cap (.const 1)) (.const 7))
      tplBuildBuf cap swSz swSz
        (tplEvalNatPred (inBuf.shift 1) (.lt (.loopVar 0) (Wc.shift 1))
          (.add (cur.shift 1) (.mul (.loopVar 0) (swSz.shift 1))))
        (tplSwitchLen (inBuf.shift 1)
          (.natBit (substLenExpr (.loopVar 0) (Wc.shift 2)) (substLenExpr (.loopVar 0) (vc.shift 2)) (.loopVar 1))
          (.add (.add (cur.shift 1) (.mul (cap.shift 1) (swSz.shift 1))) (.mul (.loopVar 0) (swSz.shift 1)))) cur
    | .mulUnary a b =>
      let ra := compileW d a inBuf envB cur
      cwMulUnaryStep ra (compileW d b inBuf envB (.add cur ra.1.size)) cur
    | .ite c t f =>
      let tc := compileB d c inBuf envB cur
      let rt := compileW d t inBuf envB (.add cur tc.size)
      cwIteStep tc rt (compileW d f inBuf envB (.add (.add cur tc.size) rt.1.size)) cur
    | .comp f g =>
      let rg := compileW d g inBuf envB cur; let rf := compileW (some 0) f rg.2 (.const 0) (.add cur rg.1.size)
      (.seq rg.1 rf.1, rf.2)
    | .flatMapFixed cnt wid body =>
      let cntC := clampExpr d cnt; let widC := clampExpr d wid
      let maxCnt := polyBoundToExpr cnt.polyBound (.add inBuf.cap envB)
      let maxWid := polyBoundToExpr wid.polyBound (.add inBuf.cap envB); let envB' := PolyNatExpr.add envB maxCnt
      let probe := compileW (d.map (· + 1)) body inBuf envB' (.const 0); let bodySz := probe.1.size
      let bodyCap := probe.2.cap; let iterSz := PolyNatExpr.add bodySz bodyCap
      let iterCur := PolyNatExpr.add (cur.shift 1) (.mul (.loopVar 0) (iterSz.shift 1))
      let rbIter := compileW (d.map (· + 1)) body (inBuf.shift 1) (envB'.shift 1) iterCur
      let bitCopy := GateTemplate.repeatLoop rbIter.2.cap (.const 1)
        (.leaf (.wire ((rbIter.2.shift 1).bitWire (.loopVar 0))))
      let loopTpl := GateTemplate.repeatLoop maxCnt iterSz (.seq rbIter.1 bitCopy)
      let cur₁ := PolyNatExpr.add cur (.mul maxCnt iterSz); let cap := PolyNatExpr.mul maxCnt maxWid
      let swSz := PolyNatExpr.add (.const 1) (.mul (.add inBuf.cap (.const 1)) (.const 7))
      let C := substLenExpr (.loopVar 0) (cntC.shift 2); let W := substLenExpr (.loopVar 0) (widC.shift 2)
      let q := PolyNatExpr.div (.loopVar 1) W; let r := PolyNatExpr.mod (.loopVar 1) W
      let iterWire := PolyNatExpr.add (.add (.add (cur.shift 2) (.mul q (iterSz.shift 2))) (bodySz.shift 2)) r
      let out := tplBuildBuf cap swSz swSz
        (tplEvalNatPred (inBuf.shift 1)
          (.and (.lt (.const 0) (widC.shift 1)) (.lt (.div (.loopVar 0) (widC.shift 1)) (cntC.shift 1)))
          (.add (cur₁.shift 1) (.mul (.loopVar 0) (swSz.shift 1))))
        (tplSwitchLen (inBuf.shift 1)
          (.cond (.and (.and (.lt (.const 0) W) (.lt q C)) (.lt r (bodyCap.shift 2))) (.wire iterWire) (.const false))
          (.add (.add (cur₁.shift 1) (.mul (cap.shift 1) (swSz.shift 1))) (.mul (.loopVar 0) (swSz.shift 1)))) cur₁
      (.seq loopTpl out.1, out.2)

  /-- Uniformly compiles any `BoolProg` into a nonempty `GateTemplate` whose final wire holds
  the Boolean output. -/
  def compileB (d : Option ℕ) (b : BoolProg) (inBuf : BufLayout) (envB cur : PolyNatExpr) : GateTemplate :=
    match b with
    | .natCmp p => tplEvalNatPred inBuf (clampBool d p) cur
    | .not p =>
      let tp := compileB d p inBuf envB cur
      .seq tp (.leaf (.not (.sub (.add cur tp.size) (.const 1))))
    | .and p q =>
      let tp := compileB d p inBuf envB cur; let cur₁ := PolyNatExpr.add cur tp.size
      let tq := compileB d q inBuf envB cur₁
      .seq (.seq tp tq) (.leaf (.and (.sub cur₁ (.const 1)) (.sub (.add cur₁ tq.size) (.const 1))))
    | .eqWord u v =>
      let ru := compileW d u inBuf envB cur
      cbEqWordStep ru (compileW d v inBuf envB (.add cur ru.1.size)) cur
    | .leLen u v =>
      let ru := compileW d u inBuf envB cur
      cbLeLenStep ru (compileW d v inBuf envB (.add cur ru.1.size)) cur
    | .bitAtBin w idx =>
      let rw := compileW d w inBuf envB cur
      cbBitAtBinStep rw (compileW d idx inBuf envB (.add cur rw.1.size)) cur
    | .isPair w =>
      let rw := compileW d w inBuf envB cur
      .seq rw.1 (tplFoldPairAt rw.2 (.const true) (.add cur rw.1.size))
    | .comp b g =>
      let rg := compileW d g inBuf envB cur
      .seq rg.1 (compileB (some 0) b rg.2 (.const 0) (.add cur rg.1.size))
    | .forAllIdx bnd body =>
      let bndC := clampExpr d bnd; let maxBnd := polyBoundToExpr bnd.polyBound (.add inBuf.cap envB)
      let envB' := PolyNatExpr.add envB maxBnd
      let swSz := PolyNatExpr.add (.const 1) (.mul (.add inBuf.cap (.const 1)) (.const 7))
      let bodySz := (compileB (d.map (· + 1)) body inBuf envB' (.const 0)).size
      let stepSz := PolyNatExpr.add (.add swSz bodySz) (.const 2)
      let bCur := PolyNatExpr.add (.add (cur.shift 1) (.const 1))
        (.mul (.loopVar 0) (.add (stepSz.shift 1) (.const 1)))
      let inRng := tplEvalNatPred (inBuf.shift 1) (.lt (.loopVar 0) (bndC.shift 1)) bCur
      let tBody := compileB (d.map (· + 1)) body (inBuf.shift 1) (envB'.shift 1) (.add bCur (swSz.shift 1))
      tplFold false maxBnd stepSz
        (.seq (.seq (.seq inRng tBody) (.leaf (.not (.sub (.add bCur (swSz.shift 1)) (.const 1)))))
          (.leaf (.or (.add (.add bCur (swSz.shift 1)) (bodySz.shift 1))
            (.sub (.add (.add bCur (swSz.shift 1)) (bodySz.shift 1)) (.const 1))))) cur
end
private theorem noLoopVarsExpr_tplBuildBuf {cap hs bs cur : PolyNatExpr} {hStep bStep : GateTemplate}
    (hc : noLoopVarsExpr cap) (hh : noLoopVarsExpr hs) (hb : noLoopVarsExpr bs) :
    noLoopVarsExpr (tplBuildBuf cap hs bs hStep bStep cur).1.size :=
  ⟨⟨⟨⟨hc, hh⟩, ⟨hc, hb⟩⟩, ⟨hc, trivial⟩⟩, ⟨hc, trivial⟩⟩

mutual
  private theorem compileW_size_noLoop (d : Option ℕ) (p : WordProg) (inBuf : BufLayout)
      (envB cur : PolyNatExpr) (hCap : noLoopVarsExpr inBuf.cap) (hEnv : noLoopVarsExpr envB) :
      noLoopVarsExpr (compileW d p inBuf envB cur).1.size ∧ noLoopVarsExpr (compileW d p inBuf envB cur).2.cap ∧
      (∀ (inBuf' : BufLayout) (envB' cur' : PolyNatExpr) (n : ℕ) (e₁ e₂ : List ℕ),
        inBuf'.cap.eval n e₁ = inBuf.cap.eval n e₂ → envB'.eval n e₁ = envB.eval n e₂ →
        (compileW d p inBuf' envB' cur').1.size.eval n e₁ = (compileW d p inBuf envB cur).1.size.eval n e₂ ∧
        (compileW d p inBuf' envB' cur').2.cap.eval n e₁ = (compileW d p inBuf envB cur).2.cap.eval n e₂) := by
    match p with
    | .id => exact ⟨trivial, hCap, fun _ _ _ _ _ _ hc _ => ⟨rfl, hc⟩⟩
    | .const w =>
      have hnl : noLoopVarsExpr (tplConstWord w cur).1.size :=
        ⟨(tplConstTrue_spec (numY := 0) w.length [] [] [] []).2.1, (tplConstBits_spec (numY := 0) w [] [] []).2.1⟩
      exact ⟨hnl, trivial, fun _ _ _ n e₁ e₂ _ _ => ⟨noLoopVarsExpr_eval_eq hnl n e₁ e₂, rfl⟩⟩
    | .append e₁ e₂ =>
      obtain ⟨hs1, hc1, hi1⟩ := compileW_size_noLoop d e₁ inBuf envB cur hCap hEnv
      obtain ⟨hs2, hc2, hi2⟩ := compileW_size_noLoop d e₂ inBuf envB _ hCap hEnv
      refine ⟨⟨⟨hs1, hs2⟩, noLoopVarsExpr_tplBuildBuf ⟨hc1, hc2⟩ ⟨trivial, ⟨⟨hc1, trivial⟩, trivial⟩⟩
        ⟨trivial, ⟨⟨hc1, trivial⟩, trivial⟩⟩⟩, ⟨hc1, hc2⟩, fun b' e' c' n e₁' e₂' hc he => ?_⟩
      obtain ⟨h1s, h1c⟩ := hi1 b' e' c' n e₁' e₂' hc he
      obtain ⟨h2s, h2c⟩ := hi2 b' e' (.add c' (compileW d e₁ b' e' c').1.size) n e₁' e₂' hc he
      simp [compileW, cwAppendStep, tplBuildBuf, GateTemplate.size, PolyNatExpr.eval, h1s, h1c, h2s, h2c]
    | .fst e =>
      obtain ⟨hse, hce, hie⟩ := compileW_size_noLoop d e inBuf envB cur hCap hEnv
      have hf : noLoopVarsExpr (.add (.const 1) (.mul (compileW d e inBuf envB cur).2.cap
          (.add (.add (.add (.mul (.const 2) (compileW d e inBuf envB cur).2.cap) (.const 5)) (.const 2))
            (.const 1)))) := ⟨trivial, ⟨hce, ⟨⟨⟨⟨trivial, hce⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩
      refine ⟨⟨hse, noLoopVarsExpr_tplBuildBuf hce hf hf⟩, hce, fun b' e' c' n e₁' e₂' hc he => by
        obtain ⟨h1s, h1c⟩ := hie b' e' c' n e₁' e₂' hc he
        simp [compileW, cwFstStep, tplBuildBuf, GateTemplate.size, PolyNatExpr.eval, h1s, h1c]⟩
    | .snd e =>
      obtain ⟨hse, hce, hie⟩ := compileW_size_noLoop d e inBuf envB cur hCap hEnv
      have hf : noLoopVarsExpr (.add (.const 1) (.mul (compileW d e inBuf envB cur).2.cap
          (.add (.add (.add (.mul (.const 2) (compileW d e inBuf envB cur).2.cap) (.const 5)) (.const 2))
            (.const 1)))) := ⟨trivial, ⟨hce, ⟨⟨⟨⟨trivial, hce⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩
      refine ⟨⟨hse, noLoopVarsExpr_tplBuildBuf hce hf hf⟩, hce, fun b' e' c' n e₁' e₂' hc he => by
        obtain ⟨h1s, h1c⟩ := hie b' e' c' n e₁' e₂' hc he
        simp [compileW, cwSndStep, tplBuildBuf, GateTemplate.size, PolyNatExpr.eval, h1s, h1c]⟩
    | .slice w s l =>
      obtain ⟨hsw, hcw, hiw⟩ := compileW_size_noLoop d w inBuf envB cur hCap hEnv
      obtain ⟨hss, hcs, his⟩ := compileW_size_noLoop d s inBuf envB _ hCap hEnv
      obtain ⟨hsl, _, hil⟩ := compileW_size_noLoop d l inBuf envB _ hCap hEnv
      refine ⟨⟨⟨⟨hsw, hss⟩, hsl⟩, noLoopVarsExpr_tplBuildBuf hcw ⟨⟨trivial, ⟨⟨hcs, trivial⟩, trivial⟩⟩, trivial⟩
        ⟨⟨trivial, ⟨⟨hcs, trivial⟩, trivial⟩⟩, trivial⟩⟩, hcw, fun b' e' c' n e₁' e₂' hc he => ?_⟩
      obtain ⟨hw1, hw2⟩ := hiw b' e' c' n e₁' e₂' hc he
      obtain ⟨hs1, hs2⟩ := his b' e' (.add c' (compileW d w b' e' c').1.size) n e₁' e₂' hc he
      obtain ⟨hl1, _⟩ := hil b' e' (.add (.add c' (compileW d w b' e' c').1.size)
        (compileW d s b' e' (.add c' (compileW d w b' e' c').1.size)).1.size) n e₁' e₂' hc he
      simp [compileW, cwSliceStep, tplBuildBuf, GateTemplate.size, PolyNatExpr.eval, hw1, hw2, hs1, hs2, hl1]
    | .unpad w =>
      obtain ⟨hsw, hcw, hiw⟩ := compileW_size_noLoop d w inBuf envB cur hCap hEnv
      have hh : noLoopVarsExpr (.add (.const 1) (.mul (compileW d w inBuf envB cur).2.cap (.const 2))) :=
        ⟨trivial, ⟨hcw, trivial⟩⟩
      refine ⟨⟨hsw, noLoopVarsExpr_tplBuildBuf hcw hh ⟨hh, trivial⟩⟩, hcw, fun b' e' c' n e₁' e₂' hc he => by
        obtain ⟨hw1, hw2⟩ := hiw b' e' c' n e₁' e₂' hc he
        simp [compileW, cwUnpadStep, tplBuildBuf, GateTemplate.size, PolyNatExpr.eval, hw1, hw2]⟩
    | .unaryExpr e =>
      have hc0 := noLoopVars_polyBoundToExpr e.polyBound (show noLoopVarsExpr (.add inBuf.cap envB) from ⟨hCap, hEnv⟩)
      exact ⟨noLoopVarsExpr_tplBuildBuf hc0 ⟨trivial, ⟨⟨hCap, trivial⟩, trivial⟩⟩ ⟨trivial, ⟨⟨hCap, trivial⟩, trivial⟩⟩,
        hc0, fun _ _ _ _ _ _ hc he => by
          simp [compileW, tplBuildBuf, GateTemplate.size, PolyNatExpr.eval, eval_polyBoundToExpr, hc, he]⟩
    | .natBits W v =>
      have hc0 := noLoopVars_polyBoundToExpr W.polyBound (show noLoopVarsExpr (.add inBuf.cap envB) from ⟨hCap, hEnv⟩)
      exact ⟨noLoopVarsExpr_tplBuildBuf hc0 ⟨trivial, ⟨⟨hCap, trivial⟩, trivial⟩⟩ ⟨trivial, ⟨⟨hCap, trivial⟩, trivial⟩⟩,
        hc0, fun _ _ _ _ _ _ hc he => by
          simp [compileW, tplBuildBuf, GateTemplate.size, PolyNatExpr.eval, eval_polyBoundToExpr, hc, he]⟩
    | .mulUnary a b =>
      obtain ⟨hsa, hca, hia⟩ := compileW_size_noLoop d a inBuf envB cur hCap hEnv
      obtain ⟨hsb, hcb, hib⟩ := compileW_size_noLoop d b inBuf envB _ hCap hEnv
      refine ⟨⟨⟨hsa, hsb⟩, noLoopVarsExpr_tplBuildBuf ⟨hca, hcb⟩ ⟨trivial, ⟨⟨hca, trivial⟩, trivial⟩⟩
        ⟨trivial, ⟨⟨hca, trivial⟩, trivial⟩⟩⟩, ⟨hca, hcb⟩, fun b' e' c' n e₁' e₂' hc he => ?_⟩
      obtain ⟨ha1, ha2⟩ := hia b' e' c' n e₁' e₂' hc he
      obtain ⟨hb1, hb2⟩ := hib b' e' (.add c' (compileW d a b' e' c').1.size) n e₁' e₂' hc he
      simp [compileW, cwMulUnaryStep, tplBuildBuf, GateTemplate.size, PolyNatExpr.eval, ha1, ha2, hb1, hb2]
    | .ite c t f =>
      obtain ⟨hsc, _, hic⟩ := compileB_size_noLoop d c inBuf envB cur hCap hEnv
      obtain ⟨hst, hct, hit⟩ := compileW_size_noLoop d t inBuf envB _ hCap hEnv
      obtain ⟨hsf, hcf, hif⟩ := compileW_size_noLoop d f inBuf envB _ hCap hEnv
      refine ⟨⟨⟨⟨hsc, hst⟩, hsf⟩, noLoopVarsExpr_tplBuildBuf ⟨hct, hcf⟩ trivial trivial⟩, ⟨hct, hcf⟩,
        fun b' e' c' n e₁' e₂' hc he => ?_⟩
      have hc1 := hic b' e' c' n e₁' e₂' hc he
      obtain ⟨ht1, ht2⟩ := hit b' e' (.add c' (compileB d c b' e' c').size) n e₁' e₂' hc he
      obtain ⟨hf1, hf2⟩ := hif b' e' (.add (.add c' (compileB d c b' e' c').size)
        (compileW d t b' e' (.add c' (compileB d c b' e' c').size)).1.size) n e₁' e₂' hc he
      simp [compileW, cwIteStep, tplBuildBuf, GateTemplate.size, PolyNatExpr.eval, hc1, ht1, ht2, hf1, hf2]
    | .comp f g =>
      obtain ⟨hsg, hcg, hig⟩ := compileW_size_noLoop d g inBuf envB cur hCap hEnv
      obtain ⟨hsf, hcf, hif⟩ := compileW_size_noLoop (some 0) f (compileW d g inBuf envB cur).2 (.const 0) _ hcg trivial
      refine ⟨⟨hsg, hsf⟩, hcf, fun b' e' c' n e₁' e₂' hc he => by
        obtain ⟨hg1, hg2⟩ := hig b' e' c' n e₁' e₂' hc he
        obtain ⟨hf1, hf2⟩ := hif (compileW d g b' e' c').2 (.const 0) (.add c' (compileW d g b' e' c').1.size)
          n e₁' e₂' hg2 rfl
        simp [compileW, GateTemplate.size, PolyNatExpr.eval, hg1, hf1, hf2]⟩
    | .flatMapFixed cnt wid body =>
      have hmc := noLoopVars_polyBoundToExpr cnt.polyBound (show noLoopVarsExpr (.add inBuf.cap envB) from ⟨hCap, hEnv⟩)
      have hmw := noLoopVars_polyBoundToExpr wid.polyBound (show noLoopVarsExpr (.add inBuf.cap envB) from ⟨hCap, hEnv⟩)
      have he' : noLoopVarsExpr (.add envB (polyBoundToExpr cnt.polyBound (.add inBuf.cap envB))) := ⟨hEnv, hmc⟩
      obtain ⟨hsb, hcb, hib⟩ := compileW_size_noLoop (d.map (· + 1)) body inBuf _ (.const 0) hCap he'
      refine ⟨⟨⟨hmc, ⟨hsb, hcb⟩⟩, noLoopVarsExpr_tplBuildBuf ⟨hmc, hmw⟩ ⟨trivial, ⟨⟨hCap, trivial⟩, trivial⟩⟩
        ⟨trivial, ⟨⟨hCap, trivial⟩, trivial⟩⟩⟩, ⟨hmc, hmw⟩, fun b' e' _ n e₁' e₂' hc he => by
        obtain ⟨hb1, hb2⟩ := hib b' (.add e' (polyBoundToExpr cnt.polyBound (.add b'.cap e'))) (.const 0)
          n e₁' e₂' hc (by simp [PolyNatExpr.eval, eval_polyBoundToExpr, hc, he])
        simp [compileW, tplBuildBuf, GateTemplate.size, PolyNatExpr.eval, eval_polyBoundToExpr, hc, he, hb1, hb2]⟩
  private theorem compileB_size_noLoop (d : Option ℕ) (b : BoolProg) (inBuf : BufLayout)
      (envB cur : PolyNatExpr) (hCap : noLoopVarsExpr inBuf.cap) (hEnv : noLoopVarsExpr envB) :
      noLoopVarsExpr (compileB d b inBuf envB cur).size ∧
      (∀ (n : ℕ) (env : List ℕ), 1 ≤ (compileB d b inBuf envB cur).size.eval n env) ∧
      (∀ (inBuf' : BufLayout) (envB' cur' : PolyNatExpr) (n : ℕ) (e₁ e₂ : List ℕ),
        inBuf'.cap.eval n e₁ = inBuf.cap.eval n e₂ → envB'.eval n e₁ = envB.eval n e₂ →
        (compileB d b inBuf' envB' cur').size.eval n e₁ = (compileB d b inBuf envB cur).size.eval n e₂) := by
    match b with
    | .natCmp p =>
      exact ⟨⟨trivial, ⟨⟨hCap, trivial⟩, ⟨trivial, trivial⟩⟩⟩, fun _ _ => by
          simp [compileB, tplEvalNatPred, tplSwitchLen, tplFold, GateTemplate.size, PolyNatExpr.eval],
        fun _ _ _ _ _ _ hc _ => by
          simp [compileB, tplEvalNatPred, tplSwitchLen, tplFold, GateTemplate.size, PolyNatExpr.eval, hc]⟩
    | .not p =>
      obtain ⟨hsp, _, hip⟩ := compileB_size_noLoop d p inBuf envB cur hCap hEnv
      exact ⟨⟨hsp, trivial⟩, fun _ _ => by simp [compileB, GateTemplate.size, PolyNatExpr.eval],
        fun b' e' c' n e₁ e₂ hc he => by simp [compileB, GateTemplate.size, PolyNatExpr.eval, hip b' e' c' n e₁ e₂ hc
          he]⟩
    | .and p q =>
      obtain ⟨hsp, _, hip⟩ := compileB_size_noLoop d p inBuf envB cur hCap hEnv
      obtain ⟨hsq, _, hiq⟩ := compileB_size_noLoop d q inBuf envB _ hCap hEnv
      exact ⟨⟨⟨hsp, hsq⟩, trivial⟩, fun _ _ => by simp [compileB, GateTemplate.size, PolyNatExpr.eval],
        fun b' e' c' n e₁ e₂ hc he => by
          simp [compileB, GateTemplate.size, PolyNatExpr.eval, hip b' e' c' n e₁ e₂ hc he,
            hiq b' e' (.add c' (compileB d p b' e' c').size) n e₁ e₂ hc he]⟩
    | .eqWord u v =>
      obtain ⟨hsu, hcu, hiu⟩ := compileW_size_noLoop d u inBuf envB cur hCap hEnv
      obtain ⟨hsv, hcv, hiv⟩ := compileW_size_noLoop d v inBuf envB _ hCap hEnv
      refine ⟨⟨⟨hsu, hsv⟩, ⟨trivial, ⟨⟨hcu, hcv⟩, ⟨trivial, trivial⟩⟩⟩⟩,
        fun _ _ => by simp [compileB, cbEqWordStep, tplFold, GateTemplate.size, PolyNatExpr.eval]; omega,
        fun b' e' c' n e₁ e₂ hc he => by
          obtain ⟨hu1, hu2⟩ := hiu b' e' c' n e₁ e₂ hc he
          obtain ⟨hv1, hv2⟩ := hiv b' e' (.add c' (compileW d u b' e' c').1.size) n e₁ e₂ hc he
          simp [compileB, cbEqWordStep, tplFold, GateTemplate.size, PolyNatExpr.eval, hu1, hu2, hv1, hv2]⟩
    | .leLen u v =>
      obtain ⟨hsu, hcu, hiu⟩ := compileW_size_noLoop d u inBuf envB cur hCap hEnv
      obtain ⟨hsv, _, hiv⟩ := compileW_size_noLoop d v inBuf envB _ hCap hEnv
      refine ⟨⟨⟨hsu, hsv⟩, ⟨trivial, ⟨hcu, ⟨trivial, trivial⟩⟩⟩⟩,
        fun _ _ => by simp [compileB, cbLeLenStep, tplFold, GateTemplate.size, PolyNatExpr.eval]; omega,
        fun b' e' c' n e₁ e₂ hc he => by
          obtain ⟨hu1, hu2⟩ := hiu b' e' c' n e₁ e₂ hc he
          obtain ⟨hv1, _⟩ := hiv b' e' (.add c' (compileW d u b' e' c').1.size) n e₁ e₂ hc he
          simp [compileB, cbLeLenStep, tplFold, GateTemplate.size, PolyNatExpr.eval, hu1, hu2, hv1]⟩
    | .bitAtBin w idx =>
      obtain ⟨hsw, hcw, hiw⟩ := compileW_size_noLoop d w inBuf envB cur hCap hEnv
      obtain ⟨hsi, hci, hii⟩ := compileW_size_noLoop d idx inBuf envB _ hCap hEnv
      refine ⟨⟨⟨hsw, hsi⟩, ⟨trivial, ⟨hcw, ⟨⟨⟨trivial, ⟨hci, trivial⟩⟩, trivial⟩, trivial⟩⟩⟩⟩,
        fun _ _ => by simp [compileB, cbBitAtBinStep, tplFold, GateTemplate.size, PolyNatExpr.eval]; omega,
        fun b' e' c' n e₁ e₂ hc he => by
          obtain ⟨hw1, hw2⟩ := hiw b' e' c' n e₁ e₂ hc he
          obtain ⟨hi1, hi2⟩ := hii b' e' (.add c' (compileW d w b' e' c').1.size) n e₁ e₂ hc he
          simp [compileB, cbBitAtBinStep, tplFold, GateTemplate.size, PolyNatExpr.eval, hw1, hw2, hi1, hi2]⟩
    | .isPair w =>
      obtain ⟨hsw, hcw, hiw⟩ := compileW_size_noLoop d w inBuf envB cur hCap hEnv
      refine ⟨⟨hsw, ⟨trivial, ⟨hcw, ⟨⟨⟨⟨trivial, hcw⟩, trivial⟩, trivial⟩, trivial⟩⟩⟩⟩,
        fun _ _ => by simp [compileB, tplFoldPairAt, tplFold, GateTemplate.size, PolyNatExpr.eval]; omega,
        fun b' e' c' n e₁ e₂ hc he => by
          obtain ⟨hw1, hw2⟩ := hiw b' e' c' n e₁ e₂ hc he
          simp [compileB, tplFoldPairAt, tplFold, GateTemplate.size, PolyNatExpr.eval, hw1, hw2]⟩
    | .comp b g =>
      obtain ⟨hsg, hcg, hig⟩ := compileW_size_noLoop d g inBuf envB cur hCap hEnv
      obtain ⟨hsb, hpos, hib⟩ := compileB_size_noLoop (some 0) b (compileW d g inBuf envB cur).2 (.const 0) _ hcg
        trivial
      refine ⟨⟨hsg, hsb⟩, fun n env => by
          have := hpos n env; simp [compileB, GateTemplate.size, PolyNatExpr.eval]; omega,
        fun b' e' c' n e₁ e₂ hc he => by
          obtain ⟨hg1, hg2⟩ := hig b' e' c' n e₁ e₂ hc he
          have hb1 := hib (compileW d g b' e' c').2 (.const 0) (.add c' (compileW d g b' e' c').1.size) n e₁ e₂ hg2 rfl
          simp [compileB, GateTemplate.size, PolyNatExpr.eval, hg1, hb1]⟩
    | .forAllIdx bnd body =>
      have hmb := noLoopVars_polyBoundToExpr bnd.polyBound (show noLoopVarsExpr (.add inBuf.cap envB) from ⟨hCap, hEnv⟩)
      have he' : noLoopVarsExpr (.add envB (polyBoundToExpr bnd.polyBound (.add inBuf.cap envB))) := ⟨hEnv, hmb⟩
      obtain ⟨hsb, _, hib⟩ := compileB_size_noLoop (d.map (· + 1)) body inBuf _ (.const 0) hCap he'
      refine ⟨⟨trivial, ⟨hmb, ⟨⟨⟨⟨trivial, ⟨⟨hCap, trivial⟩, trivial⟩⟩, hsb⟩, trivial⟩, trivial⟩⟩⟩,
        fun _ _ => by simp [compileB, tplFold, GateTemplate.size, PolyNatExpr.eval],
        fun b' e' _ n e₁ e₂ hc he => by
          have hb1 := hib b' (.add e' (polyBoundToExpr bnd.polyBound (.add b'.cap e'))) (.const 0)
            n e₁ e₂ hc (by simp [PolyNatExpr.eval, eval_polyBoundToExpr, hc, he])
          simp [compileB, tplFold, GateTemplate.size, PolyNatExpr.eval, eval_polyBoundToExpr, hc, he, hb1]⟩
end
private theorem flatMap_fixWidth_len (C W : ℕ) (f : ℕ → Word) :
    ((List.range C).flatMap fun k => fixWidth W (f k)).length = C * W := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, ih,
      fixWidth_length, Nat.succ_mul]
private theorem fixWidth_getD_of_lt {W r : ℕ} (u : Word) (hr : r < W) :
    (fixWidth W u).getD r false = u.getD r false := by
  simp only [fixWidth, List.getD_eq_getElem?_getD]
  by_cases hru : r < u.length
  · have hlt : r < (u.take W).length := by simp [List.length_take]; omega
    rw [List.getElem?_append_left hlt, List.getElem?_take_of_lt hr]
  · have hge : (u.take W).length ≤ r := by simp [List.length_take]; omega
    rw [List.getElem?_append_right hge]
    have hsub : r - (u.take W).length < W - u.length := by simp [List.length_take]; omega
    rw [List.getElem?_eq_getElem (by simpa using hsub), List.getElem_replicate,
      List.getElem?_eq_none (by omega : u.length ≤ r)]; rfl
private theorem flatMap_fixWidth_getD (C W : ℕ) (f : ℕ → Word) (p : ℕ) :
    ((List.range C).flatMap fun k => fixWidth W (f k)).getD p false =
      if 0 < W ∧ p / W < C then (f (p / W)).getD (p % W) false else false := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hlen : ((List.range C).flatMap fun k => fixWidth W (f k)).length = C * W :=
      flatMap_fixWidth_len C W f
    by_cases hW : 0 < W
    · by_cases hp : p < C * W
      · have hq : p / W < C := (Nat.div_lt_iff_lt_mul hW).mpr hp
        have hp' : p < ((List.range C).flatMap fun k => fixWidth W (f k)).length := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hp', ← List.getD_eq_getElem?_getD, ih]
        simp [hW, hq, show p / W < C + 1 by omega]
      · have hge : ((List.range C).flatMap fun k => fixWidth W (f k)).length ≤ p := by omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen]
        by_cases hp2 : p < (C + 1) * W
        · have hq : p / W = C := by
            have h1 := (Nat.le_div_iff_mul_le hW).mpr (by omega : C * W ≤ p)
            have h2 := (Nat.div_lt_iff_lt_mul hW).mpr hp2; omega
          have hrem : p - C * W = p % W := by have hd := Nat.div_add_mod p W; rw [hq, Nat.mul_comm] at hd; omega
          rw [hrem, ← List.getD_eq_getElem?_getD, fixWidth_getD_of_lt _ (Nat.mod_lt p hW)]; simp [hW, hq]
        · have hq : ¬(p / W < C + 1) := fun hlt => hp2 ((Nat.div_lt_iff_lt_mul hW).mp hlt)
          rw [List.getElem?_eq_none (by rw [fixWidth_length]; rw [Nat.succ_mul] at hp2; omega)]; simp [hW, hq]
    · have hW0 : W = 0 := by omega
      subst hW0
      have hnil : ((List.range C).flatMap fun k => fixWidth 0 (f k)) = [] := by simp [fixWidth]
      rw [hnil]; simp [fixWidth]
private theorem polyBound_eval_le_of_buf {e : PolyNatExpr} {inBuf : BufLayout} {envB : PolyNatExpr}
    {x acc w : Word} {env : List ℕ} {d : Option ℕ}
    (hEnv : noLoopVarsExpr envB) (hMax : maxEnv (envView d env) ≤ envB.eval x.length [])
    (hbuf : BufRepresents inBuf x.length env acc w) :
    e.eval w.length (envView d env) ≤ (polyBoundToExpr e.polyBound (.add inBuf.cap envB)).eval x.length env := by
  rw [eval_polyBoundToExpr, PolyNatExpr.eval, noLoopVarsExpr_eval_eq hEnv x.length env []]
  exact e.eval_le_polyBound (M := inBuf.cap.eval x.length env + envB.eval x.length [])
    (by have := hbuf.1; omega) (by omega)
private theorem tplSwitchLen_sizeValid (src : BufLayout) (br : LeafGate) (cur : PolyNatExpr) :
    (tplSwitchLen src br cur).SizeValid :=
  ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩,
    fun _ _ _ => rfl⟩⟩
private theorem tplFoldPairAt_sizeValid (src : BufLayout) (ex : LeafGate) (cur : PolyNatExpr) :
    (tplFoldPairAt src ex cur).SizeValid :=
  ⟨trivial, ⟨⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, ⟨⟨trivial, trivial⟩, fun _ _ _ => rfl⟩⟩⟩,
    trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, fun n i e => by
      simp [tplIsPairAt, tplFold, GateTemplate.size, BufLayout.shift, PolyNatExpr.eval]; omega⟩⟩
private theorem eval_bufReadHas {numY : ℕ} {buf : BufLayout} {idx : PolyNatExpr} {x y z w : Word}
    {env : List ℕ} (hbuf : BufRepresents buf x.length env z w) :
    ((LeafGate.cond (.lt idx buf.cap) (.wire (buf.hasWire idx)) (.const false)).instantiate x env).wf numY z.length ∧
    evalGate y z ((LeafGate.cond (.lt idx buf.cap) (.wire (buf.hasWire idx)) (.const false)).instantiate x env) =
      decide (idx.eval x.length env < w.length) := by
  rcases hbuf with ⟨hwL, hbl, hhas, _⟩
  simp only [LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, BufLayout.hasWire]
  by_cases hlt : idx.eval x.length env < buf.cap.eval x.length env
  · simp only [hlt, decide_true, ↓reduceIte, Gate.wf, evalGate]; exact ⟨by omega, hhas _ hlt⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Gate.wf, evalGate]
    exact ⟨trivial, by rw [Bool.eq_iff_iff]; simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff]; omega⟩
private theorem eval_bufReadBit {numY : ℕ} {buf : BufLayout} {idx : PolyNatExpr} {x y z w : Word}
    {env : List ℕ} (hbuf : BufRepresents buf x.length env z w) :
    ((LeafGate.cond (.lt idx buf.cap) (.wire (buf.bitWire idx)) (.const false)).instantiate x env).wf numY z.length ∧
    evalGate y z ((LeafGate.cond (.lt idx buf.cap) (.wire (buf.bitWire idx)) (.const false)).instantiate x env) =
      w.getD (idx.eval x.length env) false := by
  rcases hbuf with ⟨hwL, hbl, _, hbit⟩
  simp only [LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, BufLayout.bitWire]
  by_cases hlt : idx.eval x.length env < buf.cap.eval x.length env
  · simp only [hlt, decide_true, ↓reduceIte, Gate.wf, evalGate]; exact ⟨by omega, hbit _ hlt⟩
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, Gate.wf, evalGate]
    exact ⟨trivial, by simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_none (by omega : w.length ≤ idx.eval x.length env)]⟩
private theorem gatesWf_seq_of_eval {numY : ℕ} {t₁ t₂ : GateTemplate} {x y acc : Word} {env : List ℕ}
    (hwf₁ : GatesWf numY acc.length (t₁.instantiate x env))
    (hwf₂ : GatesWf numY (evalGatesAux y acc (t₁.instantiate x env)).length (t₂.instantiate x env)) :
    GatesWf numY acc.length ((GateTemplate.seq t₁ t₂).instantiate x env) := by
  simp only [GateTemplate.instantiate, gatesWf_append]
  exact ⟨hwf₁, by simpa [evalGatesAux_length] using hwf₂⟩
private theorem eval_seq_len {t : GateTemplate} {x y acc : Word} {env : List ℕ} {cur : PolyNatExpr}
    (hv : t.SizeValid) (hacc : acc.length = cur.eval x.length env) :
    (evalGatesAux y acc (t.instantiate x env)).length = (PolyNatExpr.add cur t.size).eval x.length env := by
  rw [evalGatesAux_length, t.instantiate_length hv, hacc]; rfl
private theorem eval_tplBuildBuf_switch {numY : ℕ} {src : BufLayout} {cap cur : PolyNatExpr}
    (hasLeaf bitLeaf : LeafGate) {x y acc wSrc wOut : Word} {env : List ℕ}
    (hacc : acc.length = cur.eval x.length env) (hsrc : BufRepresents src x.length env acc wSrc)
    (hwOut : wOut.length ≤ cap.eval x.length env) (hVal bVal : ℕ → ℕ → Bool)
    (hHasEq : ∀ i < cap.eval x.length env, hVal i wSrc.length = decide (i < wOut.length))
    (hBitEq : ∀ i < cap.eval x.length env, bVal i wSrc.length = wOut.getD i false)
    (hHasBr : ∀ i < cap.eval x.length env, ∀ L ≤ src.cap.eval x.length env, ∀ z : Word, acc.length ≤ z.length →
      (∀ j < acc.length, z.getD j false = acc.getD j false) →
      (hasLeaf.instantiate x (L :: i :: env)).wf numY z.length ∧
      evalGate y z (hasLeaf.instantiate x (L :: i :: env)) = hVal i L)
    (hBitBr : ∀ i < cap.eval x.length env, ∀ L ≤ src.cap.eval x.length env, ∀ z : Word, acc.length ≤ z.length →
      (∀ j < acc.length, z.getD j false = acc.getD j false) →
      (bitLeaf.instantiate x (L :: i :: env)).wf numY z.length ∧
      evalGate y z (bitLeaf.instantiate x (L :: i :: env)) = bVal i L) :
    let swSz := PolyNatExpr.add (.const 1) (.mul (.add src.cap (.const 1)) (.const 7))
    let hasStep := tplSwitchLen (src.shift 1) hasLeaf (.add (cur.shift 1) (.mul (.loopVar 0) (swSz.shift 1)))
    let bitStep := tplSwitchLen (src.shift 1) bitLeaf
      (.add (.add (cur.shift 1) (.mul (cap.shift 1) (swSz.shift 1))) (.mul (.loopVar 0) (swSz.shift 1)))
    let res := tplBuildBuf cap swSz swSz hasStep bitStep cur
    res.1.SizeValid ∧ GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env)) wOut := by
  let swSz := PolyNatExpr.add (.const 1) (.mul (.add src.cap (.const 1)) (.const 7))
  have hswPos : 1 ≤ swSz.eval x.length env := by simp [swSz, PolyNatExpr.eval]
  have hswSz : ∀ (L : LeafGate) (cE : PolyNatExpr) (n i : ℕ) (e : List ℕ),
      (tplSwitchLen (src.shift 1) L cE).size.eval n (i :: e) = swSz.eval n e := fun _ _ _ _ _ => by
    simp [tplSwitchLen, tplFold, GateTemplate.size, BufLayout.shift, swSz, PolyNatExpr.eval]
  have hswStep : ∀ (leaf : LeafGate) (cE : PolyNatExpr) (v : ℕ → ℕ → Bool) (wEq : ℕ → Bool),
      (∀ i < cap.eval x.length env, v i wSrc.length = wEq i) →
      (∀ i < cap.eval x.length env, ∀ L ≤ src.cap.eval x.length env, ∀ z : Word, acc.length ≤ z.length →
        (∀ j < acc.length, z.getD j false = acc.getD j false) →
        (leaf.instantiate x (L :: i :: env)).wf numY z.length ∧
        evalGate y z (leaf.instantiate x (L :: i :: env)) = v i L) →
      ∀ i < cap.eval x.length env, ∀ acc_i : Word, acc_i.length = cE.eval x.length (i :: env) →
      acc.length ≤ acc_i.length → (∀ j < acc.length, acc_i.getD j false = acc.getD j false) →
      GatesWf numY acc_i.length ((tplSwitchLen (src.shift 1) leaf cE).instantiate x (i :: env)) ∧
      (evalGatesAux y acc_i ((tplSwitchLen (src.shift 1) leaf cE).instantiate x (i :: env))).getD
        (acc_i.length + swSz.eval x.length env - 1) false = wEq i := fun leaf cE v wEq hE hB i hi acc_i hcE hle hpre =>
    have hsw := eval_tplSwitchLen (numY := numY) (src := src.shift 1) (branch := leaf) (cur := cE) (x := x) (y := y)
      (acc := acc_i) (w := wSrc) (env := i :: env) (v i) hcE (hsrc.shift_of_prefix hle hpre)
      (fun L hL z hzl hzpre => hB i hi L (by simpa [BufLayout.shift] using hL) z (Nat.le_trans hle hzl)
        (fun t ht => by rw [hzpre t (Nat.lt_of_lt_of_le ht hle)]; exact hpre t ht))
    ⟨hsw.2.1, by rw [show acc_i.length + swSz.eval x.length env - 1 =
      acc_i.length + ((src.shift 1).cap.eval x.length (i :: env) + 1) * 7 by
        simp [swSz, BufLayout.shift, PolyNatExpr.eval]; omega, hsw.2.2, hE i hi]⟩
  exact eval_tplBuildBuf (numY := numY) (cap := cap) (hasSize := swSz) (bitSize := swSz)
    (cur := cur) (x := x) (y := y) (acc := acc) (w := wOut) (env := env) hacc hwOut
    (tplSwitchLen_sizeValid _ _ _) (tplSwitchLen_sizeValid _ _ _) (hswSz _ _) (hswSz _ _) hswPos hswPos
    (fun i hi acc_i hlen hpre => hswStep hasLeaf (.add (cur.shift 1) (.mul (.loopVar 0) (swSz.shift 1)))
      hVal (fun i => decide (i < wOut.length)) hHasEq hHasBr i hi acc_i
      (by simpa [PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen)
      (by rw [hlen, ← hacc]; omega) hpre)
    (fun i hi acc_i hlen hpre => hswStep bitLeaf
      (.add (.add (cur.shift 1) (.mul (cap.shift 1) (swSz.shift 1))) (.mul (.loopVar 0) (swSz.shift 1)))
      bVal (fun i => wOut.getD i false) hBitEq hBitBr i hi acc_i
      (by simpa [PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen)
      (by rw [hlen, ← hacc]; omega) hpre)
private theorem eval_tplBuildBuf_pair {numY : ℕ} {src : BufLayout} {cur : PolyNatExpr}
    (hasEx bitEx : LeafGate) {x y acc wSrc wOut : Word} {env : List ℕ}
    (hCap : noLoopVarsExpr src.cap) (hacc : acc.length = cur.eval x.length env)
    (hsrc : BufRepresents src x.length env acc wSrc) (hwOut : wOut.length ≤ src.cap.eval x.length env)
    (hVal bVal : ℕ → ℕ → Bool)
    (hHasEq : ∀ i < src.cap.eval x.length env, ((List.range (src.cap.eval x.length env)).any fun k =>
        decide (2 * k + 1 ≤ wSrc.length) && !(wSrc.getD k false) &&
          ((List.range k).all fun j => wSrc.getD j false) && hVal i k) = decide (i < wOut.length))
    (hBitEq : ∀ i < src.cap.eval x.length env, ((List.range (src.cap.eval x.length env)).any fun k =>
        decide (2 * k + 1 ≤ wSrc.length) && !(wSrc.getD k false) &&
          ((List.range k).all fun j => wSrc.getD j false) && bVal i k) = wOut.getD i false)
    (hHasBr : ∀ i < src.cap.eval x.length env, ∀ k < src.cap.eval x.length env, ∀ z : Word, acc.length ≤ z.length →
      (∀ j < acc.length, z.getD j false = acc.getD j false) →
      (hasEx.instantiate x (k :: i :: env)).wf numY z.length ∧
      evalGate y z (hasEx.instantiate x (k :: i :: env)) = hVal i k)
    (hBitBr : ∀ i < src.cap.eval x.length env, ∀ k < src.cap.eval x.length env, ∀ z : Word, acc.length ≤ z.length →
      (∀ j < acc.length, z.getD j false = acc.getD j false) →
      (bitEx.instantiate x (k :: i :: env)).wf numY z.length ∧
      evalGate y z (bitEx.instantiate x (k :: i :: env)) = bVal i k) :
    let fSz := PolyNatExpr.add (.const 1)
      (.mul src.cap (.add (.add (.add (.mul (.const 2) src.cap) (.const 5)) (.const 2)) (.const 1)))
    let hasStep := tplFoldPairAt (src.shift 1) hasEx (.add (cur.shift 1) (.mul (.loopVar 0) (fSz.shift 1)))
    let bitStep := tplFoldPairAt (src.shift 1) bitEx
      (.add (.add (cur.shift 1) (.mul (src.cap.shift 1) (fSz.shift 1))) (.mul (.loopVar 0) (fSz.shift 1)))
    let res := tplBuildBuf src.cap fSz fSz hasStep bitStep cur
    res.1.SizeValid ∧ GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env)) wOut := by
  let fSz := PolyNatExpr.add (.const 1)
    (.mul src.cap (.add (.add (.add (.mul (.const 2) src.cap) (.const 5)) (.const 2)) (.const 1)))
  have hfPos : 1 ≤ fSz.eval x.length env := by simp [fSz, PolyNatExpr.eval]
  have hfSz : ∀ (ex : LeafGate) (cE : PolyNatExpr) (n i : ℕ) (e : List ℕ),
      (tplFoldPairAt (src.shift 1) ex cE).size.eval n (i :: e) = fSz.eval n e := fun _ _ _ _ _ => by
    simp [tplFoldPairAt, tplFold, GateTemplate.size, BufLayout.shift, fSz, PolyNatExpr.eval]
  have hfpStep : ∀ (ex : LeafGate) (cE : PolyNatExpr) (v : ℕ → ℕ → Bool) (wEq : ℕ → Bool),
      (∀ i < src.cap.eval x.length env, ((List.range (src.cap.eval x.length env)).any fun k =>
        decide (2 * k + 1 ≤ wSrc.length) && !(wSrc.getD k false) &&
          ((List.range k).all fun j => wSrc.getD j false) && v i k) = wEq i) →
      (∀ i < src.cap.eval x.length env, ∀ k < src.cap.eval x.length env, ∀ z : Word, acc.length ≤ z.length →
        (∀ j < acc.length, z.getD j false = acc.getD j false) →
        (ex.instantiate x (k :: i :: env)).wf numY z.length ∧
        evalGate y z (ex.instantiate x (k :: i :: env)) = v i k) →
      ∀ i < src.cap.eval x.length env, ∀ acc_i : Word, acc_i.length = cE.eval x.length (i :: env) →
      acc.length ≤ acc_i.length → (∀ j < acc.length, acc_i.getD j false = acc.getD j false) →
      GatesWf numY acc_i.length ((tplFoldPairAt (src.shift 1) ex cE).instantiate x (i :: env)) ∧
      (evalGatesAux y acc_i ((tplFoldPairAt (src.shift 1) ex cE).instantiate x (i :: env))).getD
        (acc_i.length + fSz.eval x.length env - 1) false = wEq i := fun ex cE v wEq hEq hBr i hi acc_i hcE hle hpre =>
    have hfp := eval_tplFoldPairAt (numY := numY) (src := src.shift 1) (extra := ex) (cur := cE) (x := x) (y := y)
      (acc := acc_i) (w := wSrc) (env := i :: env) (v i) (noLoopVarsExpr_shift hCap 1) hcE
      (hsrc.shift_of_prefix hle hpre) (fun k hk z hzl hzpre => hBr i hi k (by simpa [BufLayout.shift] using hk) z
        (Nat.le_trans hle hzl) (fun t ht => by rw [hzpre t (Nat.lt_of_lt_of_le ht hle)]; exact hpre t ht))
    ⟨hfp.2.2.2.1, by
      rw [show acc_i.length + fSz.eval x.length env - 1 = acc_i.length + (src.shift 1).cap.eval x.length (i :: env) *
        (2 * (src.shift 1).cap.eval x.length (i :: env) + 8) by
          simp only [fSz, BufLayout.shift, PolyNatExpr.eval, PolyNatExpr.eval_shift_one]
          rw [show 2 * src.cap.eval x.length env + 5 + 2 + 1 = 2 * src.cap.eval x.length env + 8 by omega]; omega,
        hfp.2.2.2.2]; simpa [BufLayout.shift] using hEq i hi⟩
  exact eval_tplBuildBuf (numY := numY) (cap := src.cap) (hasSize := fSz) (bitSize := fSz)
    (cur := cur) (x := x) (y := y) (acc := acc) (w := wOut) (env := env) hacc hwOut
    (tplFoldPairAt_sizeValid _ _ _) (tplFoldPairAt_sizeValid _ _ _) (hfSz _ _) (hfSz _ _) hfPos hfPos
    (fun i hi acc_i hlen hpre => hfpStep hasEx (.add (cur.shift 1) (.mul (.loopVar 0) (fSz.shift 1)))
      hVal (fun i => decide (i < wOut.length)) hHasEq hHasBr i hi acc_i
      (by simpa [PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen)
      (by rw [hlen, ← hacc]; omega) hpre)
    (fun i hi acc_i hlen hpre => hfpStep bitEx
      (.add (.add (cur.shift 1) (.mul (src.cap.shift 1) (fSz.shift 1))) (.mul (.loopVar 0) (fSz.shift 1)))
      bVal (fun i => wOut.getD i false) hBitEq hBitBr i hi acc_i
      (by simpa [PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen)
      (by rw [hlen, ← hacc]; omega) hpre)
private theorem eval_seq_leaf_and {numY : ℕ} {t : GateTemplate} {g : LeafGate} {cE sz : PolyNatExpr}
    {x y acc : Word} {env : List ℕ} {v1 v2 : Bool}
    (hv : t.SizeValid) (hacc : acc.length = cE.eval x.length env)
    (hsz : t.size.eval x.length env = sz.eval x.length env) (hpos : 1 ≤ sz.eval x.length env)
    (hwfT : GatesWf numY acc.length (t.instantiate x env))
    (hvalT : (evalGatesAux y acc (t.instantiate x env)).getD (acc.length + sz.eval x.length env - 1) false = v1)
    (hg : (g.instantiate x env).wf numY (evalGatesAux y acc (t.instantiate x env)).length ∧
      evalGate y (evalGatesAux y acc (t.instantiate x env)) (g.instantiate x env) = v2) :
    let tpl := GateTemplate.seq (.seq t (.leaf g))
      (.leaf (.and (.sub (.add cE sz) (.const 1)) (.add cE sz)))
    GatesWf numY acc.length (tpl.instantiate x env) ∧
    (evalGatesAux y acc (tpl.instantiate x env)).getD (acc.length + sz.eval x.length env + 1) false = (v1 && v2) := by
  have hzT : (evalGatesAux y acc (t.instantiate x env)).length = acc.length + sz.eval x.length env := by
    rw [evalGatesAux_length, t.instantiate_length hv, hsz]
  refine ⟨gatesWf_seq_of_eval (y := y) (gatesWf_seq_of_eval (y := y) hwfT ⟨hg.1, trivial⟩) (by
      simp only [GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton, GatesWf,
        LeafGate.instantiate, Gate.wf, PolyNatExpr.eval, List.length_append, List.length_singleton,
        ← hacc, hzT]; exact ⟨⟨by omega, by omega⟩, trivial⟩), ?_⟩
  let zT := evalGatesAux y acc (t.instantiate x env)
  simp only [GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton, LeafGate.instantiate,
    PolyNatExpr.eval, ← hacc]
  change (evalGatesAux y (zT ++ [evalGate y zT (g.instantiate x env)])
    [Gate.and (acc.length + sz.eval x.length env - 1) (acc.length + sz.eval x.length env)]).getD
    (acc.length + sz.eval x.length env + 1) false = _
  rw [hg.2, evalGatesAux_singleton]
  have hlen1 : (zT ++ [v2]).length = acc.length + sz.eval x.length env + 1 := by simp [zT, hzT]
  rw [← hlen1, getD_append_singleton_last]
  have h1 : (zT ++ [v2]).getD (acc.length + sz.eval x.length env - 1) false =
      zT.getD (acc.length + sz.eval x.length env - 1) false := by
    have hlt : acc.length + sz.eval x.length env - 1 < zT.length := by rw [show zT.length = _ from hzT]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  have h2 : (zT ++ [v2]).getD (acc.length + sz.eval x.length env) false = v2 := by
    rw [show acc.length + sz.eval x.length env = zT.length from hzT.symm]; exact getD_append_singleton_last zT _
  change ((zT ++ [v2]).getD _ false && (zT ++ [v2]).getD _ false) = _; rw [h1, h2, hvalT]
private theorem compileW_append_spec {numY : ℕ} {r₁ r₂ : GateTemplate × BufLayout} {cur : PolyNatExpr}
    {x y acc w₁ w₂ : Word} {env : List ℕ}
    (hv1 : r₁.1.SizeValid) (hv2 : r₂.1.SizeValid) (hacc : acc.length = cur.eval x.length env)
    (hwf1 : GatesWf numY acc.length (r₁.1.instantiate x env))
    (hb1 : BufRepresents r₁.2 x.length env (evalGatesAux y acc (r₁.1.instantiate x env)) w₁)
    (hwf2 : GatesWf numY (evalGatesAux y acc (r₁.1.instantiate x env)).length (r₂.1.instantiate x env))
    (hb2 : BufRepresents r₂.2 x.length env (evalGatesAux y (evalGatesAux y acc (r₁.1.instantiate x env))
      (r₂.1.instantiate x env)) w₂) :
    let res := cwAppendStep r₁ r₂ cur; res.1.SizeValid ∧ GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env)) (w₁ ++ w₂) := by
  let z₁ := evalGatesAux y acc (r₁.1.instantiate x env); let z₂ := evalGatesAux y z₁ (r₂.1.instantiate x env)
  have hz2 : z₂.length = (PolyNatExpr.add (.add cur r₁.1.size) r₂.1.size).eval x.length env :=
    eval_seq_len hv2 (eval_seq_len hv1 hacc)
  have hb1_2 := hb1.mono (y := y) (gs := r₂.1.instantiate x env)
  have hbuild := eval_tplBuildBuf_switch (numY := numY) (src := r₁.2) (cap := .add r₁.2.cap r₂.2.cap)
    (cur := .add (.add cur r₁.1.size) r₂.1.size) (wOut := w₁ ++ w₂)
    (.cond (.lt (.loopVar 1) (.loopVar 0)) (.const true)
      (.cond (.lt (.sub (.loopVar 1) (.loopVar 0)) (r₂.2.cap.shift 2))
        (.wire ((r₂.2.shift 2).hasWire (.sub (.loopVar 1) (.loopVar 0)))) (.const false)))
    (.cond (.lt (.loopVar 1) (.loopVar 0))
      (.cond (.lt (.loopVar 1) (r₁.2.cap.shift 2)) (.wire ((r₁.2.shift 2).bitWire (.loopVar 1))) (.const false))
      (.cond (.lt (.sub (.loopVar 1) (.loopVar 0)) (r₂.2.cap.shift 2))
        (.wire ((r₂.2.shift 2).bitWire (.sub (.loopVar 1) (.loopVar 0)))) (.const false)))
    hz2 hb1_2 (by simp [PolyNatExpr.eval]; have := hb1.1; have := hb2.1; omega)
    (fun i L₁ => decide (i < L₁ + w₂.length))
    (fun i L₁ => if i < L₁ then w₁.getD i false else w₂.getD (i - L₁) false)
    (fun _ _ => by simp)
    (fun i _ => by
      by_cases hlt : i < w₁.length
      · simp [hlt, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
      · simp [hlt, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : w₁.length ≤ i)])
    (fun i _ L₁ _ z hzl hzpre => by
      have hr := eval_bufReadHas (numY := numY) (idx := .sub (.loopVar 1) (.loopVar 0)) (y := y) (env := L₁ :: i :: env)
        (hb2.of_prefix hzl hzpre).shift_two
      simp only [BufLayout.shift_cap] at hr
      change Gate.wf numY z.length (if decide (i < L₁) = true then Gate.const true else _) ∧
        evalGate y z (if decide (i < L₁) = true then Gate.const true else _) = decide (i < L₁ + w₂.length)
      by_cases hlt : i < L₁
      · simp [hlt, Gate.wf, evalGate]; omega
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; refine ⟨hr.1, ?_⟩
        rw [hr.2, Bool.eq_iff_iff]; simp only [PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ,
          decide_eq_true_eq]; omega)
    (fun i _ L₁ _ z hzl hzpre => by
      have hr1 := eval_bufReadBit (numY := numY) (idx := .loopVar 1) (y := y) (env := L₁ :: i :: env)
        (hb1_2.of_prefix hzl hzpre).shift_two
      have r2 := eval_bufReadBit (numY := numY) (idx := .sub (.loopVar 1) (.loopVar 0)) (y := y) (env := L₁ :: i :: env)
        (hb2.of_prefix hzl hzpre).shift_two
      simp only [BufLayout.shift_cap] at hr1 r2
      change Gate.wf numY z.length (if decide (i < L₁) = true then _ else _) ∧
        evalGate y z (if decide (i < L₁) = true then _ else _) = _
      by_cases hlt : i < L₁
      · simp only [hlt, decide_true, ↓reduceIte]
        simpa [PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ] using hr1
      · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
        simpa [PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ] using r2)
  exact ⟨⟨⟨hv1, hv2⟩, hbuild.1⟩, gatesWf_seq_of_eval (gatesWf_seq_of_eval hwf1 hwf2)
      (by simpa [cwAppendStep, GateTemplate.instantiate, evalGatesAux_append, z₁, z₂] using hbuild.2.1),
    by simpa [cwAppendStep, GateTemplate.instantiate, evalGatesAux_append, z₁, z₂] using hbuild.2.2⟩
private theorem compileW_fst_spec {numY : ℕ} {re : GateTemplate × BufLayout} {cur : PolyNatExpr}
    {x y acc we : Word} {env : List ℕ}
    (hce : noLoopVarsExpr re.2.cap) (hve : re.1.SizeValid) (hacc : acc.length = cur.eval x.length env)
    (hwfe : GatesWf numY acc.length (re.1.instantiate x env))
    (hbe : BufRepresents re.2 x.length env (evalGatesAux y acc (re.1.instantiate x env)) we) :
    let res := cwFstStep re cur; res.1.SizeValid ∧ GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env)) (fstWord we) := by
  let ze := evalGatesAux y acc (re.1.instantiate x env); have hze := eval_seq_len hve hacc (y := y)
  set L := re.2.cap.eval x.length env; let idxF : PolyNatExpr := .add (.add (.loopVar 0) (.const 1)) (.loopVar 1)
  have hbuild := eval_tplBuildBuf_pair (numY := numY) (src := re.2) (cur := .add cur re.1.size)
    (y := y) (wOut := fstWord we)
    (.cond (.lt (.loopVar 1) (.loopVar 0)) (.const true) (.const false))
    (.cond (.and (.lt (.loopVar 1) (.loopVar 0)) (.lt idxF (re.2.cap.shift 2)))
      (.wire ((re.2.shift 2).bitWire idxF)) (.const false))
    hce hze hbe (Nat.le_trans (fstWord_length_le we) hbe.1)
    (fun i k => decide (i < k))
    (fun i k => if i < k ∧ k + 1 + i < L then we.getD (k + 1 + i) false else false)
    (fun i _ => by
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨k, _, ⟨⟨h1, h2⟩, h3⟩, hik⟩ => by rw [(fstWord_of_isPairAt ⟨h1, h2, h3⟩).1]; exact hik, fun hlt => ?_⟩
      cases hu : unpairWord we with
      | none => simp [fstWord, hu] at hlt
      | some p =>
        have hp := (unpairWord_eq_some_iff_isPairAt we p.1.length).mp ⟨p.1, p.2, hu, rfl⟩
        have hf := (fstWord_of_isPairAt hp).1
        exact ⟨p.1.length, by have := hp.1; have := hbe.1; omega, ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩, by omega⟩)
    (fun i _ => by
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨k, _, ⟨⟨h1, h2⟩, h3⟩, hbit⟩ => by
        split_ifs at hbit with hc; rw [(fstWord_of_isPairAt ⟨h1, h2, h3⟩).2 i hc.1]; exact hbit, fun hbit => ?_⟩
      have hilt : i < (fstWord we).length := by
        by_contra hge
        have : (fstWord we).getD i false = false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (fstWord we).length ≤ i)]
        rw [this] at hbit; cases hbit
      cases hu : unpairWord we with
      | none => simp [fstWord, hu] at hilt
      | some p =>
        have hp := (unpairWord_eq_some_iff_isPairAt we p.1.length).mp ⟨p.1, p.2, hu, rfl⟩
        have hf := fstWord_of_isPairAt hp
        refine ⟨p.1.length, by have := hp.1; have := hbe.1; omega, ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩, ?_⟩
        have hc : i < p.1.length ∧ p.1.length + 1 + i < L := ⟨by omega, by have := hp.1; have := hbe.1; omega⟩
        rw [ite_eq_left_iff.mpr (fun h => (h hc).elim), ← hf.2 i (by omega)]; exact hbit)
    (fun i _ k _ _ _ _ => by
      simp only [LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ]
      by_cases hik : i < k <;> simp [hik, Gate.wf, evalGate])
    (fun i _ k _ z hzl hzpre => by
      rcases hbe with ⟨_, hbelen, _, hbebit⟩
      simp only [idxF, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, eval_shift_two,
        BufLayout.bitWire, BufLayout.shift, List.getD_cons_zero, List.getD_cons_succ]
      by_cases hc : i < k ∧ k + 1 + i < L
      · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte, Gate.wf, evalGate, L]
        exact ⟨by omega, by rw [hzpre _ (by omega)]; exact hbebit (k + 1 + i) hc.2⟩
      · simp [hc, show (decide (i < k) && decide (k + 1 + i < L)) = false by
          rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto, Gate.wf, evalGate, L])
  exact ⟨⟨hve, hbuild.1⟩, gatesWf_seq_of_eval hwfe hbuild.2.1,
    by simpa [cwFstStep, GateTemplate.instantiate, evalGatesAux_append, ze] using hbuild.2.2⟩
private theorem compileW_snd_spec {numY : ℕ} {re : GateTemplate × BufLayout} {cur : PolyNatExpr}
    {x y acc we : Word} {env : List ℕ}
    (hce : noLoopVarsExpr re.2.cap) (hve : re.1.SizeValid) (hacc : acc.length = cur.eval x.length env)
    (hwfe : GatesWf numY acc.length (re.1.instantiate x env))
    (hbe : BufRepresents re.2 x.length env (evalGatesAux y acc (re.1.instantiate x env)) we) :
    let res := cwSndStep re cur; res.1.SizeValid ∧ GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env)) (sndWord we) := by
  let ze := evalGatesAux y acc (re.1.instantiate x env); have hze := eval_seq_len hve hacc (y := y)
  let idxS : PolyNatExpr := .add (.add (.mul (.const 2) (.loopVar 0)) (.const 1)) (.loopVar 1)
  have hbuild := eval_tplBuildBuf_pair (numY := numY) (src := re.2) (cur := .add cur re.1.size)
    (.cond (.lt idxS (re.2.cap.shift 2)) (.wire ((re.2.shift 2).hasWire idxS)) (.const false))
    (.cond (.lt idxS (re.2.cap.shift 2)) (.wire ((re.2.shift 2).bitWire idxS)) (.const false))
    hce hze hbe (Nat.le_trans (sndWord_length_le we) hbe.1)
    (fun i k => decide (2 * k + 1 + i < we.length)) (fun i k => we.getD (2 * k + 1 + i) false)
    (fun i _ => by
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨k, _, ⟨⟨h1, h2⟩, h3⟩, hlt⟩ => by rw [(sndWord_of_isPairAt ⟨h1, h2, h3⟩).1]; omega, fun hlt => ?_⟩
      cases hu : unpairWord we with
      | none => simp [sndWord, hu] at hlt
      | some p =>
        have hp := (unpairWord_eq_some_iff_isPairAt we p.1.length).mp ⟨p.1, p.2, hu, rfl⟩
        have hs := (sndWord_of_isPairAt hp).1
        exact ⟨p.1.length, by have := hp.1; have := hbe.1; omega, ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩, by omega⟩)
    (fun i _ => by
      rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨k, _, ⟨⟨h1, h2⟩, h3⟩, hbit⟩ => by rw [(sndWord_of_isPairAt ⟨h1, h2, h3⟩).2 i]; exact hbit,
        fun hbit => ?_⟩
      have hilt : i < (sndWord we).length := by
        by_contra hge
        have : (sndWord we).getD i false = false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (sndWord we).length ≤ i)]
        rw [this] at hbit; cases hbit
      cases hu : unpairWord we with
      | none => simp [sndWord, hu] at hilt
      | some p =>
        have hp := (unpairWord_eq_some_iff_isPairAt we p.1.length).mp ⟨p.1, p.2, hu, rfl⟩
        exact ⟨p.1.length, by have := hp.1; have := hbe.1; omega, ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩,
          by rw [← (sndWord_of_isPairAt hp).2 i]; exact hbit⟩)
    (fun _ _ _ _ _ hzl hzpre => by
      simpa [idxS, PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ] using
        eval_bufReadHas (numY := numY) (idx := idxS) (y := y) (hbe.of_prefix hzl hzpre).shift_two)
    (fun _ _ _ _ _ hzl hzpre => by
      simpa [idxS, PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ] using
        eval_bufReadBit (numY := numY) (idx := idxS) (y := y) (hbe.of_prefix hzl hzpre).shift_two)
  exact ⟨⟨hve, hbuild.1⟩, gatesWf_seq_of_eval hwfe hbuild.2.1,
    by simpa [cwSndStep, GateTemplate.instantiate, evalGatesAux_append, ze] using hbuild.2.2⟩
private theorem compileW_slice_spec {numY : ℕ} {rw_ rs rl : GateTemplate × BufLayout} {cur : PolyNatExpr}
    {x y acc ww ws wl : Word} {env : List ℕ}
    (hvw : rw_.1.SizeValid) (hvs : rs.1.SizeValid) (hvl : rl.1.SizeValid)
    (hacc : acc.length = cur.eval x.length env)
    (hwfw : GatesWf numY acc.length (rw_.1.instantiate x env))
    (hbw : BufRepresents rw_.2 x.length env (evalGatesAux y acc (rw_.1.instantiate x env)) ww)
    (hwfs : GatesWf numY (evalGatesAux y acc (rw_.1.instantiate x env)).length (rs.1.instantiate x env))
    (hbs : BufRepresents rs.2 x.length env (evalGatesAux y (evalGatesAux y acc (rw_.1.instantiate x env))
      (rs.1.instantiate x env)) ws)
    (hwfl : GatesWf numY (evalGatesAux y (evalGatesAux y acc (rw_.1.instantiate x env)) (rs.1.instantiate x
      env)).length (rl.1.instantiate x env))
    (hbl : BufRepresents rl.2 x.length env (evalGatesAux y (evalGatesAux y (evalGatesAux y acc (rw_.1.instantiate x
      env)) (rs.1.instantiate x env)) (rl.1.instantiate x env)) wl) :
    let res := cwSliceStep rw_ rs rl cur; res.1.SizeValid ∧ GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env)) ((ww.drop ws.length).take
      wl.length) := by
  let zw := evalGatesAux y acc (rw_.1.instantiate x env); let zs := evalGatesAux y zw (rs.1.instantiate x env)
  let zl := evalGatesAux y zs (rl.1.instantiate x env)
  let cur₃ := PolyNatExpr.add (.add (.add cur rw_.1.size) rs.1.size) rl.1.size
  have hzl : zl.length = cur₃.eval x.length env := eval_seq_len hvl (eval_seq_len hvs (eval_seq_len hvw hacc))
  have hbw3 := (hbw.mono (y := y) (gs := rs.1.instantiate x env)).mono (y := y) (gs := rl.1.instantiate x env)
  have hbs3 := hbs.mono (y := y) (gs := rl.1.instantiate x env)
  let swSz := PolyNatExpr.add (.const 1) (.mul (.add rs.2.cap (.const 1)) (.const 7))
  let stSz := PolyNatExpr.add swSz (.const 2)
  let inL : LeafGate :=
    .cond (.lt (.loopVar 0) (rl.2.cap.shift 1)) (.wire ((rl.2.shift 1).hasWire (.loopVar 0))) (.const false)
  let stepOf := fun (br : LeafGate) (cE : PolyNatExpr) => GateTemplate.seq
    (.seq (tplSwitchLen (rs.2.shift 1) br cE) (.leaf inL))
    (.leaf (.and (.sub (.add cE (swSz.shift 1)) (.const 1)) (.add cE (swSz.shift 1))))
  have hstep : ∀ (br : LeafGate) (cE : PolyNatExpr) (i : ℕ) (acc_i : Word) (f : ℕ → Bool),
      acc_i.length = cE.eval x.length (i :: env) → zl.length ≤ acc_i.length →
      (∀ j < zl.length, acc_i.getD j false = zl.getD j false) →
      (∀ Ls ≤ rs.2.cap.eval x.length env, ∀ z : Word, acc_i.length ≤ z.length →
        (∀ j < acc_i.length, z.getD j false = acc_i.getD j false) →
        (br.instantiate x (Ls :: i :: env)).wf numY z.length ∧
          evalGate y z (br.instantiate x (Ls :: i :: env)) = f Ls) →
      GatesWf numY acc_i.length ((stepOf br cE).instantiate x (i :: env)) ∧
      (evalGatesAux y acc_i ((stepOf br cE).instantiate x (i :: env))).getD
        (acc_i.length + stSz.eval x.length env - 1) false = (f ws.length && decide (i < wl.length)) := by
    intro br cE i acc_i f hcE hle hpre hbr
    have hsw := eval_tplSwitchLen (numY := numY) (src := rs.2.shift 1) (branch := br) (cur := cE) (x := x) (y := y)
      (acc := acc_i) (w := ws) (env := i :: env) f hcE (hbs3.shift_of_prefix hle hpre)
      (fun Ls hLs z hzl' hzpre => hbr Ls (by simpa [BufLayout.shift] using hLs) z hzl' hzpre)
    have hinL := eval_bufReadHas (numY := numY) (idx := .loopVar 0) (y := y)
      ((hbl.shift_of_prefix (i := i) hle hpre).mono (y := y)
        (gs := (tplSwitchLen (rs.2.shift 1) br cE).instantiate x (i :: env)))
    have hsa := eval_seq_leaf_and (numY := numY) (cE := cE) (sz := swSz.shift 1) (g := inL) (v1 := f ws.length)
      hsw.1 hcE (by simp [tplSwitchLen, tplFold, GateTemplate.size, BufLayout.shift, swSz, PolyNatExpr.eval])
      (by simp [swSz, PolyNatExpr.eval]) hsw.2.1
      (by rw [show acc_i.length + (swSz.shift 1).eval x.length (i :: env) - 1 =
            acc_i.length + ((rs.2.shift 1).cap.eval x.length (i :: env) + 1) * 7 by
              simp [swSz, BufLayout.shift, PolyNatExpr.eval]; omega]; exact hsw.2.2)
      (by simpa [inL, PolyNatExpr.eval, List.getD_cons_zero] using hinL)
    exact ⟨hsa.1, by
      rw [show acc_i.length + stSz.eval x.length env - 1 =
        acc_i.length + (swSz.shift 1).eval x.length (i :: env) + 1 by simp [stSz, swSz, PolyNatExpr.eval]; omega]
      exact hsa.2⟩
  let cH := PolyNatExpr.add (cur₃.shift 1) (.mul (.loopVar 0) (stSz.shift 1))
  let cB := PolyNatExpr.add (.add (cur₃.shift 1) (.mul (rw_.2.cap.shift 1) (stSz.shift 1)))
    (.mul (.loopVar 0) (stSz.shift 1))
  have hbuild := eval_tplBuildBuf (numY := numY) (cap := rw_.2.cap) (hasSize := stSz) (bitSize := stSz)
    (hasStep := stepOf (.cond (.lt (.add (.loopVar 1) (.loopVar 0)) (rw_.2.cap.shift 2))
      (.wire ((rw_.2.shift 2).hasWire (.add (.loopVar 1) (.loopVar 0)))) (.const false)) cH)
    (bitStep := stepOf (.cond (.lt (.add (.loopVar 1) (.loopVar 0)) (rw_.2.cap.shift 2))
      (.wire ((rw_.2.shift 2).bitWire (.add (.loopVar 1) (.loopVar 0)))) (.const false)) cB)
    (cur := cur₃) (x := x) (y := y) (acc := zl) (w := (ww.drop ws.length).take wl.length) (env := env)
    hzl (by simp [List.length_take, List.length_drop]; have := hbw.1; omega)
    ⟨⟨tplSwitchLen_sizeValid _ _ _, trivial⟩, trivial⟩ ⟨⟨tplSwitchLen_sizeValid _ _ _, trivial⟩, trivial⟩
    (fun _ _ _ => by simp [stepOf, tplSwitchLen, tplFold, GateTemplate.size, BufLayout.shift, stSz, swSz,
      PolyNatExpr.eval])
    (fun _ _ _ => by simp [stepOf, tplSwitchLen, tplFold, GateTemplate.size, BufLayout.shift, stSz, swSz,
      PolyNatExpr.eval])
    (by simp [stSz, swSz, PolyNatExpr.eval]) (by simp [stSz, swSz, PolyNatExpr.eval])
    (fun i _ acc_i hlen_i hpre => by
      have hleZ : zl.length ≤ acc_i.length := by rw [hlen_i, ← hzl]; omega
      have hst := hstep _ cH i acc_i (fun Ls => decide (i + Ls < ww.length))
        (by simpa [cH, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_i)
        hleZ hpre (fun Ls _ z hzl2 hzpre => by
          simpa [PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ] using
            eval_bufReadHas (numY := numY) (idx := .add (.loopVar 1) (.loopVar 0)) (y := y)
              (hbw3.of_prefix (Nat.le_trans hleZ hzl2) (fun t ht => by
                rw [hzpre t (Nat.lt_of_lt_of_le ht hleZ)]; exact hpre t ht)).shift_two)
      exact ⟨hst.1, by rw [hst.2, Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq,
        List.length_take, List.length_drop]; omega⟩)
    (fun i _ acc_i hlen_i hpre => by
      have hleZ : zl.length ≤ acc_i.length := by rw [hlen_i, ← hzl]; omega
      have hst := hstep _ cB i acc_i (fun Ls => ww.getD (i + Ls) false)
        (by simpa [cB, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_i)
        hleZ hpre (fun Ls _ z hzl2 hzpre => by
          simpa [PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ] using
            eval_bufReadBit (numY := numY) (idx := .add (.loopVar 1) (.loopVar 0)) (y := y)
              (hbw3.of_prefix (Nat.le_trans hleZ hzl2) (fun t ht => by
                rw [hzpre t (Nat.lt_of_lt_of_le ht hleZ)]; exact hpre t ht)).shift_two)
      refine ⟨hst.1, ?_⟩; rw [hst.2]
      by_cases hilt : i < wl.length
      · simp [hilt, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hilt, List.getElem?_drop, Nat.add_comm]
      · simp [hilt, List.getD_eq_getElem?_getD])
  exact ⟨⟨⟨⟨hvw, hvs⟩, hvl⟩, hbuild.1⟩, gatesWf_seq_of_eval (gatesWf_seq_of_eval (gatesWf_seq_of_eval hwfw hwfs)
      (by simpa [GateTemplate.instantiate, evalGatesAux_append, zw, zs] using hwfl))
      (by simpa [cwSliceStep, stepOf, GateTemplate.instantiate, evalGatesAux_append, zw, zs, zl] using hbuild.2.1),
    by simpa [cwSliceStep, stepOf, GateTemplate.instantiate, evalGatesAux_append, zw, zs, zl] using hbuild.2.2⟩
private theorem compileW_unpad_spec {numY : ℕ} {rw_ : GateTemplate × BufLayout} {cur : PolyNatExpr}
    {x y acc ww : Word} {env : List ℕ}
    (hvw : rw_.1.SizeValid) (hacc : acc.length = cur.eval x.length env)
    (hwfw : GatesWf numY acc.length (rw_.1.instantiate x env))
    (hbw : BufRepresents rw_.2 x.length env (evalGatesAux y acc (rw_.1.instantiate x env)) ww) :
    let res := cwUnpadStep rw_ cur; res.1.SizeValid ∧ GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env)) (decodePad ww) := by
  let zw := evalGatesAux y acc (rw_.1.instantiate x env)
  have hzw : zw.length = (PolyNatExpr.add cur rw_.1.size).eval x.length env := eval_seq_len hvw hacc (y := y)
  let hSz := PolyNatExpr.add (.const 1) (.mul rw_.2.cap (.const 2)); let bSz := PolyNatExpr.add hSz (.const 2)
  let fB := fun cE => tplFold true (rw_.2.cap.shift 1) (.const 1)
    (.leaf (.cond (.lt (.loopVar 1) (.loopVar 0)) (.wire ((rw_.2.shift 2).bitWire (.loopVar 0))) (.const false))) cE
  have hfoldSpec : ∀ (cE : PolyNatExpr) (i : ℕ) (acc_i : Word),
      acc_i.length = cE.eval x.length (i :: env) → zw.length ≤ acc_i.length →
      (∀ j < zw.length, acc_i.getD j false = zw.getD j false) →
      GatesWf numY acc_i.length ((fB cE).instantiate x (i :: env)) ∧
      (evalGatesAux y acc_i ((fB cE).instantiate x (i :: env))).getD
        (acc_i.length + hSz.eval x.length env - 1) false = decide (i < (decodePad ww).length) := by
    intro cE i acc_i hcE hle hpre
    have hf := eval_tplFold (numY := numY) (isOr := true) (bound := rw_.2.cap.shift 1) (bodySize := .const 1)
      (body := .leaf (.cond (.lt (.loopVar 1) (.loopVar 0)) (.wire ((rw_.2.shift 2).bitWire (.loopVar 0))) (.const
        false)))
      (cur := cE) (x := x) (y := y) (acc := acc_i) (env := i :: env) hcE trivial (fun _ _ _ => rfl)
      (by simp [PolyNatExpr.eval]) (fun r => decide (i < r) && ww.getD r false) (fun r hr acc_r hlen_r hpre_r => by
        have hr' : r < rw_.2.cap.eval x.length env := by simpa [PolyNatExpr.eval_shift_one] using hr
        have hacr : acc_i.length ≤ acc_r.length := by rw [hlen_r, ← hcE]; omega
        rcases hbw with ⟨_, hbwLen, _, hbwBit⟩
        have hbwLen' : rw_.2.base.eval x.length env + 2 * rw_.2.cap.eval x.length env ≤ zw.length := hbwLen
        refine ⟨by simp only [GateTemplate.instantiate, GatesWf, LeafGate.instantiate, PolyNatBool.eval,
          PolyNatExpr.eval,
          eval_shift_two, BufLayout.bitWire, BufLayout.shift, List.getD_cons_zero, List.getD_cons_succ]
                   refine ⟨?_, trivial⟩; split_ifs; · simp only [Gate.wf]; omega
                   · trivial, ?_⟩
        simp only [GateTemplate.instantiate, evalGatesAux_singleton, LeafGate.instantiate, PolyNatBool.eval,
          PolyNatExpr.eval, eval_shift_two, BufLayout.bitWire, BufLayout.shift, List.getD_cons_zero,
          List.getD_cons_succ, Nat.add_sub_cancel, getD_append_singleton_last]
        by_cases hir : i < r
        · simp only [hir, decide_true, ↓reduceIte, evalGate, Bool.true_and]
          rw [hpre_r _ (by omega), hpre _ (by omega)]; exact hbwBit r hr'
        · simp [hir, evalGate])
    refine ⟨hf.2.1, ?_⟩
    rw [show acc_i.length + hSz.eval x.length env - 1 = acc_i.length + (rw_.2.cap.shift 1).eval x.length (i :: env) *
          ((PolyNatExpr.const 1).eval x.length (i :: env) + 1) by
          simp [hSz, PolyNatExpr.eval, PolyNatExpr.eval_shift_one]; omega,
      hf.2.2, Bool.eq_iff_iff]
    simp only [↓reduceIte, PolyNatExpr.eval_shift_one, List.any_eq_true, List.mem_range,
      Bool.and_eq_true, decide_eq_true_eq, (decodePad_bit_spec ww).1]
    exact ⟨fun ⟨r, _, hir, htr⟩ => ⟨r, hir, (by
        by_contra hge
        have : ww.getD r false = false := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : ww.length ≤ r)]
        rw [this] at htr; cases htr), htr⟩, fun ⟨r, hir, _, htr⟩ => ⟨r, by have := hbw.1; omega, hir, htr⟩⟩
  let cur₁ := PolyNatExpr.add cur rw_.1.size
  let cH := PolyNatExpr.add (cur₁.shift 1) (.mul (.loopVar 0) (hSz.shift 1))
  let cB := PolyNatExpr.add (.add (cur₁.shift 1) (.mul (rw_.2.cap.shift 1) (hSz.shift 1))) (.mul (.loopVar 0) (bSz.shift
    1))
  have hbuild := eval_tplBuildBuf (numY := numY) (cap := rw_.2.cap) (hasSize := hSz) (bitSize := bSz) (hasStep := fB cH)
    (bitStep := .seq (.seq (fB cB) (.leaf (.wire ((rw_.2.shift 1).bitWire (.loopVar 0)))))
      (.leaf (.and (.sub (.add cB (hSz.shift 1)) (.const 1)) (.add cB (hSz.shift 1)))))
    (cur := cur₁) (x := x) (y := y) (acc := zw) (w := decodePad ww) (env := env) hzw (Nat.le_trans (decodePad_length_le
      ww) hbw.1)
    ⟨trivial, ⟨⟨trivial, trivial⟩, fun _ _ _ => rfl⟩⟩ ⟨⟨⟨trivial, ⟨⟨trivial, trivial⟩, fun _ _ _ => rfl⟩⟩, trivial⟩,
      trivial⟩
    (fun _ _ _ => by simp [fB, tplFold, GateTemplate.size, PolyNatExpr.eval, hSz])
    (fun _ _ _ => by simp [fB, tplFold, GateTemplate.size, PolyNatExpr.eval, bSz, hSz])
    (by simp [hSz, PolyNatExpr.eval]) (by simp [bSz, hSz, PolyNatExpr.eval])
    (fun i _ acc_i hlen_i hpre => hfoldSpec cH i acc_i
      (by simpa [cH, cur₁, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_i)
      (by rw [hlen_i, ← hzw]; omega) hpre)
    (fun i hi acc_i hlen_i hpre => by
      have hcB : acc_i.length = cB.eval x.length (i :: env) := by
        simpa [cB, cur₁, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_i
      have hleZ : zw.length ≤ acc_i.length := by rw [hlen_i, ← hzw]; omega
      obtain ⟨hwfF, hvalF⟩ := hfoldSpec cB i acc_i hcB hleZ hpre
      rcases (hbw.shift_of_prefix (i := i) hleZ hpre).mono (y := y) (gs := (fB cB).instantiate x (i :: env)) with
        ⟨_, hbzLen, _, hbzBit⟩
      have hsa := eval_seq_leaf_and (numY := numY) (cE := cB) (sz := hSz.shift 1)
        (g := .wire ((rw_.2.shift 1).bitWire (.loopVar 0))) (t := fB cB)
        ⟨trivial, ⟨⟨trivial, trivial⟩, fun _ _ _ => rfl⟩⟩ hcB (by simp [fB, tplFold, GateTemplate.size, hSz,
          PolyNatExpr.eval])
        (by simp [hSz, PolyNatExpr.eval]) hwfF (by simpa [PolyNatExpr.eval] using hvalF)
        (by simp only [LeafGate.instantiate, Gate.wf, evalGate, BufLayout.bitWire, BufLayout.shift,
              PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] at hbzLen ⊢
            exact ⟨by omega, by simpa [BufLayout.shift, PolyNatExpr.eval] using hbzBit i (by simpa [BufLayout.shift]
              using hi)⟩)
      exact ⟨hsa.1, by rw [show acc_i.length + bSz.eval x.length env - 1 = acc_i.length + (hSz.shift 1).eval x.length (i
        :: env) + 1 by
          simp [bSz, hSz, PolyNatExpr.eval]; omega, hsa.2, (decodePad_bit_spec ww).2 i, List.getD_eq_getElem?_getD]⟩)
  exact ⟨⟨hvw, hbuild.1⟩, gatesWf_seq_of_eval hwfw hbuild.2.1,
    by simpa [cwUnpadStep, GateTemplate.instantiate, evalGatesAux_append, zw] using hbuild.2.2⟩
private theorem compileW_mulUnary_spec {numY : ℕ} {ra rb : GateTemplate × BufLayout} {cur : PolyNatExpr}
    {x y acc wa wb : Word} {env : List ℕ}
    (hva : ra.1.SizeValid) (hvb : rb.1.SizeValid) (hacc : acc.length = cur.eval x.length env)
    (hwfa : GatesWf numY acc.length (ra.1.instantiate x env))
    (hba : BufRepresents ra.2 x.length env (evalGatesAux y acc (ra.1.instantiate x env)) wa)
    (hwfb : GatesWf numY (evalGatesAux y acc (ra.1.instantiate x env)).length (rb.1.instantiate x env))
    (hbb : BufRepresents rb.2 x.length env (evalGatesAux y (evalGatesAux y acc (ra.1.instantiate x env))
      (rb.1.instantiate x env)) wb) :
    let res := cwMulUnaryStep ra rb cur; res.1.SizeValid ∧ GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env)) (List.replicate (wa.length *
      wb.length) true) := by
  let za := evalGatesAux y acc (ra.1.instantiate x env); let zb := evalGatesAux y za (rb.1.instantiate x env)
  have hzb := eval_seq_len hvb (eval_seq_len hva hacc (y := y)) (y := y)
  have hba2 := hba.mono (y := y) (gs := rb.1.instantiate x env)
  let leaf : LeafGate := .cond (.and (.lt (.const 0) (.loopVar 0))
    (.lt (.div (.loopVar 1) (.loopVar 0)) (rb.2.cap.shift 2)))
    (.wire ((rb.2.shift 2).hasWire (.div (.loopVar 1) (.loopVar 0)))) (.const false)
  have hbr : ∀ i < (PolyNatExpr.mul ra.2.cap rb.2.cap).eval x.length env,
      ∀ La ≤ ra.2.cap.eval x.length env, ∀ z : Word, zb.length ≤ z.length →
      (∀ j < zb.length, z.getD j false = zb.getD j false) →
      (leaf.instantiate x (La :: i :: env)).wf numY z.length ∧
      evalGate y z (leaf.instantiate x (La :: i :: env)) = decide (i < La * wb.length) := by
    intro i _ La _ z hzl hzpre
    rcases hbb with ⟨hwbL, hbbLen, hbbHas, _⟩
    have hbbLen' : rb.2.base.eval x.length env + 2 * rb.2.cap.eval x.length env ≤ zb.length := hbbLen
    simp only [leaf, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, eval_shift_two,
      BufLayout.hasWire, BufLayout.shift, List.getD_cons_zero, List.getD_cons_succ]
    by_cases hc : 0 < La ∧ i / La < rb.2.cap.eval x.length env
    · simp only [hc.1, hc.2, decide_true, Bool.and_self, ↓reduceIte, Gate.wf, evalGate]
      exact ⟨by omega, by rw [hzpre _ (by omega), hbbHas (i / La) hc.2,
        Bool.eq_iff_iff]; simp only [decide_eq_true_eq]; rw [Nat.div_lt_iff_lt_mul hc.1, Nat.mul_comm]⟩
    · have hf : (decide (0 < La) && decide (i / La < rb.2.cap.eval x.length env)) = false := by
        rw [Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto
      simp only [hf, Bool.false_eq_true, ↓reduceIte, Gate.wf, evalGate]; refine ⟨trivial, ?_⟩
      rw [Bool.eq_iff_iff]; simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff]; intro hilt
      have hLaPos : 0 < La := by
        by_contra h0
        have hEq0 : La = 0 := by omega
        subst hEq0; simp at hilt
      have hd : i / La < wb.length := (Nat.div_lt_iff_lt_mul hLaPos).mpr (by rwa [Nat.mul_comm])
      exact hc ⟨hLaPos, by omega⟩
  have hbuild := eval_tplBuildBuf_switch (numY := numY) (src := ra.2) (cap := .mul ra.2.cap rb.2.cap)
    (cur := .add (.add cur ra.1.size) rb.1.size) (wOut := List.replicate (wa.length * wb.length) true)
    leaf leaf hzb hba2
    (by simp only [List.length_replicate, PolyNatExpr.eval]; exact Nat.mul_le_mul hba.1 hbb.1)
    (fun i La => decide (i < La * wb.length)) (fun i La => decide (i < La * wb.length))
    (fun _ _ => by simp)
    (fun i _ => by
      by_cases hlt : i < wa.length * wb.length
      · simp [hlt, List.getD_eq_getElem?_getD]
      · simp [hlt, List.getD_eq_getElem?_getD])
    hbr hbr
  exact ⟨⟨⟨hva, hvb⟩, hbuild.1⟩, gatesWf_seq_of_eval (gatesWf_seq_of_eval hwfa hwfb)
      (by simpa [cwMulUnaryStep, GateTemplate.instantiate, evalGatesAux_append, za, zb] using hbuild.2.1),
    by simpa [cwMulUnaryStep, GateTemplate.instantiate, evalGatesAux_append, za, zb] using hbuild.2.2⟩
private theorem compileW_ite_spec {numY : ℕ} {tc : GateTemplate} {rt rf : GateTemplate × BufLayout}
    {cur : PolyNatExpr} {x y acc wt wf : Word} {condV : Bool} {env : List ℕ}
    (hcPos : 1 ≤ tc.size.eval x.length env) (hvc : tc.SizeValid) (hvt : rt.1.SizeValid) (hvf : rf.1.SizeValid)
    (hacc : acc.length = cur.eval x.length env)
    (hwfc : GatesWf numY acc.length (tc.instantiate x env))
    (hvalc : (evalGatesAux y acc (tc.instantiate x env)).getD (acc.length + tc.size.eval x.length env - 1) false =
      condV)
    (hwft : GatesWf numY (evalGatesAux y acc (tc.instantiate x env)).length (rt.1.instantiate x env))
    (hbt : BufRepresents rt.2 x.length env (evalGatesAux y (evalGatesAux y acc (tc.instantiate x env))
      (rt.1.instantiate x env)) wt)
    (hwff : GatesWf numY (evalGatesAux y (evalGatesAux y acc (tc.instantiate x env)) (rt.1.instantiate x env)).length
      (rf.1.instantiate x env))
    (hbf : BufRepresents rf.2 x.length env (evalGatesAux y (evalGatesAux y (evalGatesAux y acc (tc.instantiate x env))
      (rt.1.instantiate x env)) (rf.1.instantiate x env)) wf) :
    let res := cwIteStep tc rt rf cur; res.1.SizeValid ∧ GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env)) (if condV then wt else wf) := by
  let zc := evalGatesAux y acc (tc.instantiate x env); let zt := evalGatesAux y zc (rt.1.instantiate x env)
  let zf := evalGatesAux y zt (rf.1.instantiate x env)
  have hzc : zc.length = (PolyNatExpr.add cur tc.size).eval x.length env := eval_seq_len hvc hacc (y := y)
  have hzf : zf.length = (PolyNatExpr.add (.add (.add cur tc.size) rt.1.size) rf.1.size).eval x.length env :=
    eval_seq_len hvf (eval_seq_len hvt hzc (y := y)) (y := y)
  have hbt3 := hbt.mono (y := y) (gs := rf.1.instantiate x env)
  have hcW : zf.getD (acc.length + tc.size.eval x.length env - 1) false = condV := by
    have hlt1 : acc.length + tc.size.eval x.length env - 1 < zc.length := by rw [hzc, PolyNatExpr.eval, ← hacc]; omega
    rw [evalGatesAux_getD_prefix y zt _ (by rw [evalGatesAux_length]; omega),
      evalGatesAux_getD_prefix y zc _ hlt1]; exact hvalc
  let cW := PolyNatExpr.sub (.add cur tc.size) (.const 1)
  have hzcLe : zc.length ≤ zf.length := by rw [hzf, hzc]; simp [PolyNatExpr.eval]; omega
  have hmuxStep : ∀ (gA gB : LeafGate) (cE : PolyNatExpr) (i : ℕ) (acc_i : Word) (vT vF : Bool),
      acc_i.length = cE.eval x.length (i :: env) → zf.length ≤ acc_i.length →
      (∀ j < zf.length, acc_i.getD j false = zf.getD j false) →
      ((gA.instantiate x (i :: env)).wf numY acc_i.length ∧ evalGate y acc_i (gA.instantiate x (i :: env)) = vT) →
      ((gB.instantiate x (i :: env)).wf numY (evalGatesAux y acc_i [gA.instantiate x (i :: env)]).length ∧
        evalGate y (evalGatesAux y acc_i [gA.instantiate x (i :: env)]) (gB.instantiate x (i :: env)) = vF) →
      GatesWf numY acc_i.length ((tplLeafMux (cW.shift 1) gA gB cE).instantiate x (i :: env)) ∧
      (evalGatesAux y acc_i ((tplLeafMux (cW.shift 1) gA gB cE).instantiate x (i :: env))).getD
        (acc_i.length + (PolyNatExpr.const 6).eval x.length env - 1) false = if condV then vT else vF :=
    fun gA gB cE i acc_i vT vF hcE hle hpre hrT hrF => by
      have hm := eval_tplLeafMux (numY := numY) (c := cW.shift 1) (gA := gA) (gB := gB) (cur := cE)
        (x := x) (y := y) (acc := acc_i) (env := i :: env) hcE
        (by simp only [cW, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, ← hacc]
            rw [hzc, PolyNatExpr.eval, ← hacc] at hzcLe; omega)
        hrT.1 (by simpa [evalGatesAux_singleton] using hrF.1)
      refine ⟨hm.2.1, ?_⟩
      rw [show acc_i.length + (PolyNatExpr.const 6).eval x.length env - 1 = acc_i.length + 5 from rfl, hm.2.2,
        show acc_i.getD ((cW.shift 1).eval x.length (i :: env)) false = condV by
          simp only [cW, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, ← hacc]
          rw [hpre _ (by rw [hzc, PolyNatExpr.eval, ← hacc] at hzcLe; omega), hcW]]
      cases condV
      · simpa [evalGatesAux_singleton] using hrF.2
      · exact hrT.2
  let cur₃ := PolyNatExpr.add (.add (.add cur tc.size) rt.1.size) rf.1.size
  let cH := PolyNatExpr.add (cur₃.shift 1) (.mul (.loopVar 0) (.const 6))
  let cB := PolyNatExpr.add (.add (cur₃.shift 1) (.mul ((PolyNatExpr.add rt.2.cap rf.2.cap).shift 1) (.const 6)))
    (.mul (.loopVar 0) (.const 6))
  let gAH : LeafGate :=
    .cond (.lt (.loopVar 0) (rt.2.cap.shift 1)) (.wire ((rt.2.shift 1).hasWire (.loopVar 0))) (.const false)
  let gBH : LeafGate :=
    .cond (.lt (.loopVar 0) (rf.2.cap.shift 1)) (.wire ((rf.2.shift 1).hasWire (.loopVar 0))) (.const false)
  let gAB : LeafGate :=
    .cond (.lt (.loopVar 0) (rt.2.cap.shift 1)) (.wire ((rt.2.shift 1).bitWire (.loopVar 0))) (.const false)
  let gBB : LeafGate :=
    .cond (.lt (.loopVar 0) (rf.2.cap.shift 1)) (.wire ((rf.2.shift 1).bitWire (.loopVar 0))) (.const false)
  have hbuild := eval_tplBuildBuf (numY := numY) (cap := .add rt.2.cap rf.2.cap) (hasSize := .const 6)
    (bitSize := .const 6) (hasStep := tplLeafMux (cW.shift 1) gAH gBH cH)
    (bitStep := tplLeafMux (cW.shift 1) gAB gBB cB) (cur := cur₃)
    (x := x) (y := y) (acc := zf) (w := if condV then wt else wf) (env := env)
    hzf (by cases condV <;> simp [PolyNatExpr.eval] <;> have := hbt.1 <;> have := hbf.1 <;> omega)
    (tplLeafMux_sizeValid _ _ _ _) (tplLeafMux_sizeValid _ _ _ _)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (by simp [PolyNatExpr.eval]) (by simp [PolyNatExpr.eval])
    (fun i _ acc_i hlen_i hpre => by
      have hleZ : zf.length ≤ acc_i.length := by rw [hlen_i, ← hzf]; omega
      have h := hmuxStep gAH gBH cH i acc_i (decide (i < wt.length)) (decide (i < wf.length))
        (by simpa [cH, cur₃, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_i) hleZ hpre
        (by simpa [gAH, PolyNatExpr.eval, List.getD_cons_zero] using
          eval_bufReadHas (numY := numY) (idx := .loopVar 0) (y := y) (hbt3.shift_of_prefix (i := i) hleZ hpre))
        (by
          simpa [gBH, PolyNatExpr.eval, List.getD_cons_zero] using
            eval_bufReadHas (numY := numY) (idx := .loopVar 0) (y := y)
              ((hbf.shift_of_prefix (i := i) hleZ hpre).mono (y := y) (gs := [gAH.instantiate x (i :: env)])))
      exact ⟨h.1, by cases condV <;> exact h.2⟩)
    (fun i _ acc_i hlen_i hpre => by
      have hleZ : zf.length ≤ acc_i.length := by rw [hlen_i, ← hzf]; omega
      have h := hmuxStep gAB gBB cB i acc_i (wt.getD i false) (wf.getD i false)
        (by simpa [cB, cur₃, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_i) hleZ hpre
        (by simpa [gAB, PolyNatExpr.eval, List.getD_cons_zero] using
          eval_bufReadBit (numY := numY) (idx := .loopVar 0) (y := y) (hbt3.shift_of_prefix (i := i) hleZ hpre))
        (by
          simpa [gBB, PolyNatExpr.eval, List.getD_cons_zero] using
            eval_bufReadBit (numY := numY) (idx := .loopVar 0) (y := y)
              ((hbf.shift_of_prefix (i := i) hleZ hpre).mono (y := y) (gs := [gAB.instantiate x (i :: env)])))
      exact ⟨h.1, by cases condV <;> exact h.2⟩)
  exact ⟨⟨⟨⟨hvc, hvt⟩, hvf⟩, hbuild.1⟩, gatesWf_seq_of_eval (gatesWf_seq_of_eval (gatesWf_seq_of_eval hwfc hwft)
      (by simpa [GateTemplate.instantiate, evalGatesAux_append, zc, zt] using hwff))
      (by simpa [cwIteStep, cH, cB, cur₃, gAH, gBH, gAB, gBB, GateTemplate.instantiate, evalGatesAux_append,
        zc, zt, zf] using hbuild.2.1),
    by simpa [cwIteStep, cH, cB, cur₃, gAH, gBH, gAB, gBB, GateTemplate.instantiate, evalGatesAux_append,
      zc, zt, zf] using hbuild.2.2⟩
private theorem compileB_eqWord_spec {numY : ℕ} {ru rv : GateTemplate × BufLayout} {cur : PolyNatExpr}
    {x y acc wu wv : Word} {env : List ℕ}
    (hvu : ru.1.SizeValid) (hvv : rv.1.SizeValid) (hacc : acc.length = cur.eval x.length env)
    (hwfu : GatesWf numY acc.length (ru.1.instantiate x env))
    (hbu : BufRepresents ru.2 x.length env (evalGatesAux y acc (ru.1.instantiate x env)) wu)
    (hwfv : GatesWf numY (evalGatesAux y acc (ru.1.instantiate x env)).length (rv.1.instantiate x env))
    (hbv : BufRepresents rv.2 x.length env (evalGatesAux y (evalGatesAux y acc (ru.1.instantiate x env))
      (rv.1.instantiate x env)) wv) :
    let tpl := cbEqWordStep ru rv cur; tpl.SizeValid ∧ GatesWf numY acc.length (tpl.instantiate x env) ∧
    (evalGatesAux y acc (tpl.instantiate x env)).getD (acc.length + tpl.size.eval x.length env - 1) false = decide (wu =
      wv) := by
  let zu := evalGatesAux y acc (ru.1.instantiate x env); let zv := evalGatesAux y zu (rv.1.instantiate x env)
  have hzv : zv.length = (PolyNatExpr.add (.add cur ru.1.size) rv.1.size).eval x.length env :=
    eval_seq_len hvv (eval_seq_len hvu hacc (y := y)) (y := y)
  have hbu2 := hbu.mono (y := y) (gs := rv.1.instantiate x env)
  let cur₂ := PolyNatExpr.add (.add cur ru.1.size) rv.1.size; let cap := PolyNatExpr.add ru.2.cap rv.2.cap
  let bCur := PolyNatExpr.add (.add (cur₂.shift 1) (.const 1)) (.mul (.loopVar 0) (.const 16))
  let gUH : LeafGate := .cond (.lt (.loopVar 0) (ru.2.cap.shift 1)) (.wire ((ru.2.shift 1).hasWire (.loopVar 0)))
    (.const false)
  let gVH : LeafGate := .cond (.lt (.loopVar 0) (rv.2.cap.shift 1)) (.wire ((rv.2.shift 1).hasWire (.loopVar 0)))
    (.const false)
  let gUB : LeafGate := .cond (.lt (.loopVar 0) (ru.2.cap.shift 1)) (.wire ((ru.2.shift 1).bitWire (.loopVar 0)))
    (.const false)
  let gVB : LeafGate := .cond (.lt (.loopVar 0) (rv.2.cap.shift 1)) (.wire ((rv.2.shift 1).bitWire (.loopVar 0)))
    (.const false)
  let hIff := tplLeafIff gUH gVH bCur; let bIff := tplLeafIff gUB gVB (.add bCur (.const 7))
  let body := GateTemplate.seq (.seq hIff bIff) (.leaf (.and (.add bCur (.const 6)) (.add bCur (.const 13))))
  have hfold := eval_tplFold (numY := numY) (isOr := false) (bound := cap) (bodySize := .const 15)
    (body := body) (cur := cur₂) (x := x) (y := y) (acc := zv) (env := env) hzv
    ⟨⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩,
      ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩⟩, trivial⟩
    (fun _ _ _ => rfl) (by simp [PolyNatExpr.eval])
    (fun i => (decide (i < wu.length) == decide (i < wv.length)) && (wu.getD i false == wv.getD i false))
    (fun i _ acc_i hlen_i hpre => by
      have hleZ : zv.length ≤ acc_i.length := by rw [hlen_i, ← hzv]; omega
      have hbCur : acc_i.length = bCur.eval x.length (i :: env) := by
        simpa [bCur, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_i
      have hru1 := eval_bufReadHas (numY := numY) (idx := .loopVar 0) (y := y) (hbu2.shift_of_prefix (i := i) hleZ hpre)
      have hrv1 := eval_bufReadHas (numY := numY) (idx := .loopVar 0) (y := y)
        ((hbv.shift_of_prefix (i := i) hleZ hpre).mono (y := y) (gs := [gUH.instantiate x (i :: env)]))
      have h1 := eval_tplLeafIff (numY := numY) (gA := gUH) (gB := gVH) (cur := bCur) (x := x) (y := y)
        (acc := acc_i) (env := i :: env) hbCur hru1.1 (by simpa [evalGatesAux_singleton] using hrv1.1)
      let z1 := evalGatesAux y acc_i (hIff.instantiate x (i :: env))
      have hz1 : z1.length = acc_i.length + 7 := by rw [evalGatesAux_length, hIff.instantiate_length h1.1]; rfl
      have hru2 := eval_bufReadBit (numY := numY) (idx := .loopVar 0) (y := y)
        ((hbu2.shift_of_prefix (i := i) hleZ hpre).mono (y := y) (gs := hIff.instantiate x (i :: env)))
      have hrv2 := eval_bufReadBit (numY := numY) (idx := .loopVar 0) (y := y)
        (((hbv.shift_of_prefix (i := i) hleZ hpre).mono (y := y) (gs := hIff.instantiate x (i :: env))).mono
          (y := y) (gs := [gUB.instantiate x (i :: env)]))
      have h2 := eval_tplLeafIff (numY := numY) (gA := gUB) (gB := gVB) (cur := .add bCur (.const 7)) (x := x)
        (y := y) (acc := z1) (env := i :: env) (by rw [hz1, hbCur]; rfl) hru2.1 (by simpa [evalGatesAux_singleton] using
          hrv2.1)
      have hz2 : (evalGatesAux y z1 (bIff.instantiate x (i :: env))).length = acc_i.length + 14 := by
        rw [evalGatesAux_length, bIff.instantiate_length h2.1, hz1]; rfl
      refine ⟨gatesWf_seq_of_eval (y := y) (gatesWf_seq_of_eval (y := y) h1.2.1 h2.2.1) (by
        simp only [GateTemplate.instantiate, evalGatesAux_append, GatesWf, LeafGate.instantiate, Gate.wf,
          PolyNatExpr.eval, ← hbCur]
        rw [show (evalGatesAux y (evalGatesAux y acc_i _) _).length = _ from hz2]
        exact ⟨⟨by omega, by omega⟩, trivial⟩), ?_⟩
      simp only [body, GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton, LeafGate.instantiate,
        evalGate, PolyNatExpr.eval, ← hbCur]
      rw [show acc_i.length + 15 - 1 = (evalGatesAux y z1 (bIff.instantiate x (i :: env))).length by rw [hz2]; omega,
        getD_append_singleton_last, evalGatesAux_getD_prefix y z1 _ (by omega), h1.2.2,
        show acc_i.length + 13 = z1.length + 6 by omega, h2.2.2,
        show evalGate y (acc_i ++ [evalGate y acc_i (gUH.instantiate x (i :: env))]) (gVH.instantiate x (i :: env)) =
          decide (i < wv.length) by
          simpa [gUH, gVH, evalGatesAux_singleton, PolyNatExpr.eval, List.getD_cons_zero] using hrv1.2,
        show evalGate y acc_i (gUH.instantiate x (i :: env)) = decide (i < wu.length) by simpa [gUH, PolyNatExpr.eval,
          List.getD_cons_zero] using hru1.2,
        show evalGate y (z1 ++ [evalGate y z1 (gUB.instantiate x (i :: env))]) (gVB.instantiate x (i :: env)) = wv.getD
          i false by
          simpa [gUB, gVB, evalGatesAux_singleton, PolyNatExpr.eval, List.getD_cons_zero] using hrv2.2,
        show evalGate y z1 (gUB.instantiate x (i :: env)) = wu.getD i false by simpa [gUB, PolyNatExpr.eval,
          List.getD_cons_zero] using hru2.2])
  refine ⟨⟨⟨hvu, hvv⟩, hfold.1⟩, gatesWf_seq_of_eval (gatesWf_seq_of_eval hwfu hwfv)
      (by simpa [GateTemplate.instantiate, evalGatesAux_append, zu, zv] using hfold.2.1), ?_⟩
  simp only [cbEqWordStep, GateTemplate.instantiate, GateTemplate.size, evalGatesAux_append]
  have hres := hfold.2.2; simp only [Bool.false_eq_true, ↓reduceIte, PolyNatExpr.eval] at hres
  change (evalGatesAux y zv ((tplFold false cap (.const 15) body cur₂).instantiate x env)).getD
    (acc.length + (ru.1.size.eval x.length env + rv.1.size.eval x.length env +
      (1 + cap.eval x.length env * 16)) - 1) false = decide (wu = wv)
  rw [show acc.length + (ru.1.size.eval x.length env + rv.1.size.eval x.length env +
      (1 + cap.eval x.length env * 16)) - 1 =
      zv.length + cap.eval x.length env * 16 by rw [hzv]; simp [PolyNatExpr.eval, ← hacc]; omega,
    hres, Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨fun hall => ?_, by rintro rfl i _; exact ⟨rfl, rfl⟩⟩
  have hlenEq : wu.length = wv.length := by
    by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h := (hall wu.length (by simp [cap, PolyNatExpr.eval]; have := hbu.1; have := hbv.1; omega)).1
      simp [hlt] at h
    · have h := (hall wv.length (by simp [cap, PolyNatExpr.eval]; have := hbu.1; have := hbv.1; omega)).1
      simp [hgt] at h
  apply List.ext_getElem hlenEq; intro i hi₁ hi₂
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using
    (hall i (by simp [cap, PolyNatExpr.eval]; have := hbu.1; omega)).2
private theorem compileB_leLen_spec {numY : ℕ} {ru rv : GateTemplate × BufLayout} {cur : PolyNatExpr}
    {x y acc wu wv : Word} {env : List ℕ}
    (hvu : ru.1.SizeValid) (hvv : rv.1.SizeValid) (hacc : acc.length = cur.eval x.length env)
    (hwfu : GatesWf numY acc.length (ru.1.instantiate x env))
    (hbu : BufRepresents ru.2 x.length env (evalGatesAux y acc (ru.1.instantiate x env)) wu)
    (hwfv : GatesWf numY (evalGatesAux y acc (ru.1.instantiate x env)).length (rv.1.instantiate x env))
    (hbv : BufRepresents rv.2 x.length env (evalGatesAux y (evalGatesAux y acc (ru.1.instantiate x env))
      (rv.1.instantiate x env)) wv) :
    let tpl := cbLeLenStep ru rv cur; tpl.SizeValid ∧ GatesWf numY acc.length (tpl.instantiate x env) ∧
    (evalGatesAux y acc (tpl.instantiate x env)).getD (acc.length + tpl.size.eval x.length env - 1) false = decide
      (wu.length ≤ wv.length) := by
  let zu := evalGatesAux y acc (ru.1.instantiate x env); let zv := evalGatesAux y zu (rv.1.instantiate x env)
  have hzv : zv.length = (PolyNatExpr.add (.add cur ru.1.size) rv.1.size).eval x.length env :=
    eval_seq_len hvv (eval_seq_len hvu hacc (y := y)) (y := y)
  have hbu2 := hbu.mono (y := y) (gs := rv.1.instantiate x env); let cur₂ := PolyNatExpr.add (.add cur ru.1.size)
    rv.1.size
  let bCur := PolyNatExpr.add (.add (cur₂.shift 1) (.const 1)) (.mul (.loopVar 0) (.const 4))
  let body : GateTemplate := .seq (.seq (.leaf (.not ((ru.2.shift 1).hasWire (.loopVar 0))))
    (.leaf (.cond (.lt (.loopVar 0) (rv.2.cap.shift 1)) (.wire ((rv.2.shift 1).hasWire (.loopVar 0))) (.const false))))
    (.leaf (.or bCur (.add bCur (.const 1))))
  have hfold := eval_tplFold (numY := numY) (isOr := false) (bound := ru.2.cap) (bodySize := .const 3)
    (body := body) (cur := cur₂) (x := x) (y := y) (acc := zv) (env := env) hzv
    ⟨⟨trivial, trivial⟩, trivial⟩ (fun _ _ _ => rfl) (by simp [PolyNatExpr.eval])
    (fun i => !(decide (i < wu.length)) || decide (i < wv.length))
    (fun i hi acc_i hlen_i hpre => by
      have hleZ : zv.length ≤ acc_i.length := by rw [hlen_i, ← hzv]; omega
      have hbCur : acc_i.length = bCur.eval x.length (i :: env) := by
        simpa [bCur, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_i
      have hrv := eval_bufReadHas (numY := numY) (idx := .loopVar 0) (y := y)
        ((hbv.shift_of_prefix (i := i) hleZ hpre).mono (y := y)
          (gs := [((LeafGate.not ((ru.2.shift 1).hasWire (.loopVar 0))).instantiate x (i :: env))]))
      rcases hbu2 with ⟨_, hbuLen, hbuHas, _⟩
      have hbuLen' : ru.2.base.eval x.length env + 2 * ru.2.cap.eval x.length env ≤ zv.length := hbuLen
      refine ⟨by simp only [body, GateTemplate.instantiate, List.cons_append, List.nil_append, GatesWf]
                 exact ⟨by simp only [LeafGate.instantiate, Gate.wf, BufLayout.hasWire, BufLayout.shift,
                   PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero]; omega,
                   by simpa [evalGatesAux_singleton] using hrv.1,
                   by simp only [LeafGate.instantiate, Gate.wf, PolyNatExpr.eval, ← hbCur]; exact ⟨by omega, by omega⟩,
                     trivial⟩, ?_⟩
      simp only [body, GateTemplate.instantiate, List.cons_append, List.nil_append, evalGatesAux]
      have hv0 : evalGate y acc_i ((LeafGate.not ((ru.2.shift 1).hasWire (.loopVar 0))).instantiate x (i :: env)) =
          !(decide (i < wu.length)) := by
        simp only [LeafGate.instantiate, evalGate, BufLayout.hasWire, BufLayout.shift, PolyNatExpr.eval,
          PolyNatExpr.eval_shift_one, List.getD_cons_zero]; rw [hpre _ (by omega), hbuHas i hi]
      rw [hv0, show evalGate y (acc_i ++ [!decide (i < wu.length)]) ((LeafGate.cond (.lt (.loopVar 0) (rv.2.cap.shift
        1))
          (.wire ((rv.2.shift 1).hasWire (.loopVar 0))) (.const false)).instantiate x (i :: env)) = decide (i <
            wv.length) by
          simpa [evalGatesAux_singleton, PolyNatExpr.eval, List.getD_cons_zero, hv0] using hrv.2,
        show acc_i ++ [!decide (i < wu.length)] ++ [decide (i < wv.length)] = acc_i ++ [!decide (i < wu.length), decide
          (i < wv.length)] by simp,
        show evalGate y (acc_i ++ [!decide (i < wu.length), decide (i < wv.length)]) ((LeafGate.or bCur (.add bCur
          (.const 1))).instantiate x (i :: env)) =
          (!decide (i < wu.length) || decide (i < wv.length)) by simp [LeafGate.instantiate, evalGate, PolyNatExpr.eval,
            ← hbCur, List.getD_eq_getElem?_getD],
        show acc_i.length + (PolyNatExpr.const 3).eval x.length env - 1 = (acc_i ++ [!decide (i < wu.length), decide
          (i < wv.length)]).length by simp [PolyNatExpr.eval],
        getD_append_singleton_last])
  refine ⟨⟨⟨hvu, hvv⟩, hfold.1⟩, gatesWf_seq_of_eval (gatesWf_seq_of_eval hwfu hwfv)
      (by simpa [GateTemplate.instantiate, evalGatesAux_append, zu, zv] using hfold.2.1), ?_⟩
  simp only [cbLeLenStep, GateTemplate.instantiate, GateTemplate.size, evalGatesAux_append]
  have hres := hfold.2.2; simp only [Bool.false_eq_true, ↓reduceIte, PolyNatExpr.eval] at hres
  change (evalGatesAux y zv ((tplFold false ru.2.cap (.const 3) body cur₂).instantiate x env)).getD
    (acc.length + (ru.1.size.eval x.length env + rv.1.size.eval x.length env +
      (1 + ru.2.cap.eval x.length env * 4)) - 1) false = decide (wu.length ≤ wv.length)
  rw [show acc.length + (ru.1.size.eval x.length env + rv.1.size.eval x.length env +
      (1 + ru.2.cap.eval x.length env * 4)) - 1 =
      zv.length + ru.2.cap.eval x.length env * 4 by rw [hzv]; simp [PolyNatExpr.eval, ← hacc]; omega,
    hres, Bool.eq_iff_iff]
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  exact ⟨fun h => by by_contra hgt; have := h wv.length (by have := hbu.1; omega); omega,
    fun h i _ => if hilt : i < wu.length then Or.inr (by omega) else Or.inl hilt⟩
private theorem compileB_bitAtBin_spec {numY : ℕ} {rw_ ri : GateTemplate × BufLayout} {cur : PolyNatExpr}
    {x y acc ww wi : Word} {env : List ℕ}
    (hvw : rw_.1.SizeValid) (hvi : ri.1.SizeValid) (hacc : acc.length = cur.eval x.length env)
    (hwfw : GatesWf numY acc.length (rw_.1.instantiate x env))
    (hbw : BufRepresents rw_.2 x.length env (evalGatesAux y acc (rw_.1.instantiate x env)) ww)
    (hwfi : GatesWf numY (evalGatesAux y acc (rw_.1.instantiate x env)).length (ri.1.instantiate x env))
    (hbi : BufRepresents ri.2 x.length env (evalGatesAux y (evalGatesAux y acc (rw_.1.instantiate x env))
      (ri.1.instantiate x env)) wi) :
    let tpl := cbBitAtBinStep rw_ ri cur; tpl.SizeValid ∧ GatesWf numY acc.length (tpl.instantiate x env) ∧
    (evalGatesAux y acc (tpl.instantiate x env)).getD (acc.length + tpl.size.eval x.length env - 1) false = ww.getD
      (bitsToNat wi) false := by
  let zw := evalGatesAux y acc (rw_.1.instantiate x env); let zi := evalGatesAux y zw (ri.1.instantiate x env)
  have hzi : zi.length = (PolyNatExpr.add (.add cur rw_.1.size) ri.1.size).eval x.length env :=
    eval_seq_len hvi (eval_seq_len hvw hacc (y := y)) (y := y)
  have hbw2 := hbw.mono (y := y) (gs := ri.1.instantiate x env); let cur₂ := PolyNatExpr.add (.add cur rw_.1.size)
    ri.1.size
  let inSz := PolyNatExpr.add (.const 1) (.mul ri.2.cap (.const 8)); let bSz := PolyNatExpr.add inSz (.const 2)
  let bCur := PolyNatExpr.add (.add (cur₂.shift 1) (.const 1)) (.mul (.loopVar 0) (.add (bSz.shift 1) (.const 1)))
  let rCur := PolyNatExpr.add (.add (bCur.shift 1) (.const 1)) (.mul (.loopVar 0) (.const 8))
  let inner := tplFold false (ri.2.cap.shift 1) (.const 7) (tplLeafIff (.wire ((ri.2.shift 2).bitWire (.loopVar 0)))
    (.cond (.testBit (.loopVar 1) (.loopVar 0)) (.const true) (.const false)) rCur) bCur
  let szBit : LeafGate := .cond (.not (.lt (ri.2.cap.shift 1) (.bitLen (.loopVar 0))))
    (.wire ((rw_.2.shift 1).bitWire (.loopVar 0))) (.const false)
  let body := GateTemplate.seq (.seq inner (.leaf szBit)) (.leaf (.and (.sub (.add bCur (inSz.shift 1)) (.const 1))
    (.add bCur (inSz.shift 1))))
  have hfold := eval_tplFold (numY := numY) (isOr := true) (bound := rw_.2.cap) (bodySize := bSz)
    (body := body) (cur := cur₂) (x := x) (y := y) (acc := zi) (env := env) hzi
    ⟨⟨⟨trivial, ⟨⟨⟨⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, fun _ _ _ =>
      rfl⟩⟩, trivial⟩, trivial⟩
    (fun _ _ _ => by simp [body, inner, tplFold, tplLeafIff, GateTemplate.size, bSz, inSz, PolyNatExpr.eval]) (by simp
      [bSz, inSz, PolyNatExpr.eval])
    (fun j => ((List.range (ri.2.cap.eval x.length env)).all fun r => wi.getD r false == j.testBit r) &&
      (if Nat.size j ≤ ri.2.cap.eval x.length env then ww.getD j false else false))
    (fun j hj acc_j hlen_j hpre => by
      have hleZ : zi.length ≤ acc_j.length := by rw [hlen_j, ← hzi]; omega
      have hbCur : acc_j.length = bCur.eval x.length (j :: env) := by
        simpa [bCur, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_j
      have hinF := eval_tplFold (numY := numY) (isOr := false) (bound := ri.2.cap.shift 1) (bodySize := .const 7)
        (body := tplLeafIff (.wire ((ri.2.shift 2).bitWire (.loopVar 0)))
          (.cond (.testBit (.loopVar 1) (.loopVar 0)) (.const true) (.const false)) rCur)
        (cur := bCur) (x := x) (y := y) (acc := acc_j) (env := j :: env) hbCur
        ⟨⟨⟨⟨⟨⟨trivial, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩, trivial⟩
        (fun _ _ _ => rfl) (by simp [PolyNatExpr.eval]) (fun r => wi.getD r false == j.testBit r)
        (fun r hr acc_r hlen_r hpre_r => by
          have hr' : r < ri.2.cap.eval x.length env := by simpa [PolyNatExpr.eval_shift_one] using hr
          have hleJ : acc_j.length ≤ acc_r.length := by rw [hlen_r, ← hbCur]; omega
          rcases hbi with ⟨_, hbiLen, _, hbiBit⟩
          have hbiLen' : ri.2.base.eval x.length env + 2 * ri.2.cap.eval x.length env ≤ zi.length := hbiLen
          have hli := eval_tplLeafIff (numY := numY) (cur := rCur) (gA := .wire ((ri.2.shift 2).bitWire (.loopVar 0)))
            (gB := .cond (.testBit (.loopVar 1) (.loopVar 0)) (.const true) (.const false)) (x := x) (y := y) (acc :=
              acc_r) (env := r :: j :: env)
            (by simpa [rCur, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_r)
            (by simp only [LeafGate.instantiate, Gate.wf, BufLayout.bitWire, BufLayout.shift, PolyNatExpr.eval,
              eval_shift_two, List.getD_cons_zero]; omega)
            (by simp only [LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, List.getD_cons_zero,
              List.getD_cons_succ]; cases j.testBit r <;> trivial)
          refine ⟨hli.2.1, ?_⟩
          rw [show acc_r.length + (PolyNatExpr.const 7).eval x.length (j :: env) - 1 = acc_r.length + 6 from rfl,
            hli.2.2]
          congr 1
          · simp only [LeafGate.instantiate, evalGate, BufLayout.bitWire, BufLayout.shift, PolyNatExpr.eval,
              eval_shift_two, List.getD_cons_zero]
            rw [hpre_r _ (by omega), hpre _ (by omega)]; exact hbiBit r hr'
          · simp only [LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, List.getD_cons_zero,
              List.getD_cons_succ]; cases j.testBit r <;> rfl)
      rcases (hbw2.shift_of_prefix (i := j) hleZ hpre).mono (y := y) (gs := inner.instantiate x (j :: env)) with ⟨_,
        hbwZLen, _, hbwZBit⟩
      have hszB : (szBit.instantiate x (j :: env)).wf numY (evalGatesAux y acc_j (inner.instantiate x (j ::
        env))).length ∧
          evalGate y (evalGatesAux y acc_j (inner.instantiate x (j :: env))) (szBit.instantiate x (j :: env)) =
            if Nat.size j ≤ ri.2.cap.eval x.length env then ww.getD j false else false := by
        simp only [szBit, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval,
          PolyNatExpr.eval_shift_one, BufLayout.bitWire, BufLayout.shift, List.getD_cons_zero] at hbwZLen ⊢
        by_cases hsz : Nat.size j ≤ ri.2.cap.eval x.length env
        · simp only [hsz, show (!decide (ri.2.cap.eval x.length env < Nat.size j)) = true by
            simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega, ↓reduceIte, Gate.wf, evalGate]
          exact ⟨by omega, by simpa [BufLayout.shift, PolyNatExpr.eval] using hbwZBit j (by simpa [BufLayout.shift]
            using hj)⟩
        · simp [hsz, show (!decide (ri.2.cap.eval x.length env < Nat.size j)) = false by
            simp only [Bool.not_eq_false', decide_eq_true_eq]; omega, Gate.wf, evalGate]
      have hsa := eval_seq_leaf_and (numY := numY) (t := inner) (cE := bCur) (sz := inSz.shift 1) (g := szBit)
        (v1 := (List.range (ri.2.cap.eval x.length env)).all fun r => wi.getD r false == j.testBit r)
        hinF.1 hbCur (by simp [inner, tplFold, GateTemplate.size, inSz, PolyNatExpr.eval]) (by simp [inSz,
          PolyNatExpr.eval]) hinF.2.1
        (by have h := hinF.2.2
            simp only [Bool.false_eq_true, ↓reduceIte, PolyNatExpr.eval, PolyNatExpr.eval_shift_one] at h
            rw [show acc_j.length + (inSz.shift 1).eval x.length (j :: env) - 1 =
              acc_j.length + ri.2.cap.eval x.length env * 8 by
                simp [inSz, PolyNatExpr.eval, PolyNatExpr.eval_shift_one]; omega]; exact h) hszB
      exact ⟨hsa.1, by rw [show acc_j.length + bSz.eval x.length env - 1 =
          acc_j.length + (inSz.shift 1).eval x.length (j :: env) + 1 by
            simp [bSz, inSz, PolyNatExpr.eval, PolyNatExpr.eval_shift_one]; omega]; exact hsa.2⟩)
  refine ⟨⟨⟨hvw, hvi⟩, hfold.1⟩, gatesWf_seq_of_eval (gatesWf_seq_of_eval hwfw hwfi)
      (by simpa [GateTemplate.instantiate, evalGatesAux_append, zw, zi] using hfold.2.1), ?_⟩
  simp only [cbBitAtBinStep, GateTemplate.instantiate, GateTemplate.size, evalGatesAux_append]
  have hres := hfold.2.2; simp only [↓reduceIte] at hres
  change (evalGatesAux y zi ((tplFold true rw_.2.cap bSz body cur₂).instantiate x env)).getD
    (acc.length + (rw_.1.size.eval x.length env + ri.1.size.eval x.length env +
      (1 + rw_.2.cap.eval x.length env * (bSz.eval x.length env + 1))) - 1) false = ww.getD (bitsToNat wi) false
  rw [show acc.length + (rw_.1.size.eval x.length env + ri.1.size.eval x.length env +
      (1 + rw_.2.cap.eval x.length env * (bSz.eval x.length env + 1))) - 1 =
      zi.length + rw_.2.cap.eval x.length env * (bSz.eval x.length env + 1) by
        rw [hzi]; simp [PolyNatExpr.eval, ← hacc]; omega,
    hres, Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true, beq_iff_eq]
  refine ⟨fun ⟨j, _, hbits, hszBit⟩ => ?_, fun hbit => ?_⟩
  · split_ifs at hszBit with hsz
    have heq : bitsToNat wi = j := by
      apply Nat.eq_of_testBit_eq; intro r; rw [testBit_bitsToNat]
      by_cases hr : r < ri.2.cap.eval x.length env
      · exact hbits r hr
      · rw [show wi.getD r false = false by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by have := hbi.1; omega : wi.length ≤ r)]]
        exact (Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le (Nat.size_le.mp hsz)
          (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    rw [heq]; exact hszBit
  · have hjlt : bitsToNat wi < ww.length := by
      by_contra hge
      have : ww.getD (bitsToNat wi) false = false := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by
        omega : ww.length ≤ bitsToNat wi)]
      rw [this] at hbit; cases hbit
    have hsz : Nat.size (bitsToNat wi) ≤ ri.2.cap.eval x.length env := by
      have := (bitsToNat_eq_iff (L := ri.2.cap.eval x.length env) hbi.1).mp rfl; have := hbi.1; omega
    exact ⟨bitsToNat wi, by have := hbw.1; omega, fun r _ => (testBit_bitsToNat wi r).symm, by simpa [hsz] using hbit⟩
private theorem compileW_flatMap_spec {numY : ℕ} {d : Option ℕ} {cnt wid : PolyNatExpr} {body : WordProg}
    {inBuf : BufLayout} {envB cur : PolyNatExpr} {x y acc w : Word} {env : List ℕ}
    (hCap : noLoopVarsExpr inBuf.cap) (hEnv : noLoopVarsExpr envB)
    (hMaxEnv : maxEnv (envView d env) ≤ envB.eval x.length [])
    (hacc : acc.length = cur.eval x.length env) (hbuf : BufRepresents inBuf x.length env acc w)
    (hIH : ∀ (inBuf' : BufLayout) (envB' cur' : PolyNatExpr) (acc' : Word) (env' : List ℕ),
      noLoopVarsExpr inBuf'.cap → noLoopVarsExpr envB' →
      maxEnv (envView (d.map (· + 1)) env') ≤ envB'.eval x.length [] →
      acc'.length = cur'.eval x.length env' → BufRepresents inBuf' x.length env' acc' w →
      let res := compileW (d.map (· + 1)) body inBuf' envB' cur'
      res.1.SizeValid ∧ GatesWf numY acc'.length (res.1.instantiate x env') ∧
      BufRepresents res.2 x.length env' (evalGatesAux y acc' (res.1.instantiate x env'))
        (evalW body w (envView (d.map (· + 1)) env'))) :
    let res := compileW d (.flatMapFixed cnt wid body) inBuf envB cur
    res.1.SizeValid ∧ GatesWf numY acc.length (res.1.instantiate x env) ∧
    BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env))
      (evalW (.flatMapFixed cnt wid body) w (envView d env)) := by
  let cntC := clampExpr d cnt; let widC := clampExpr d wid
  let maxCnt := polyBoundToExpr cnt.polyBound (.add inBuf.cap envB)
  let maxWid := polyBoundToExpr wid.polyBound (.add inBuf.cap envB); let envB' := PolyNatExpr.add envB maxCnt
  have hmcNL := noLoopVars_polyBoundToExpr cnt.polyBound (show noLoopVarsExpr (.add inBuf.cap envB) from ⟨hCap, hEnv⟩)
  have he'NL : noLoopVarsExpr envB' := ⟨hEnv, hmcNL⟩
  obtain ⟨_, _, hBodyIndep⟩ := compileW_size_noLoop (d.map (· + 1)) body inBuf envB' (.const 0) hCap he'NL
  let probe := compileW (d.map (· + 1)) body inBuf envB' (.const 0)
  let bodySz := probe.1.size; let bodyCap := probe.2.cap; let iterSz := PolyNatExpr.add bodySz bodyCap
  let iterCur := PolyNatExpr.add (cur.shift 1) (.mul (.loopVar 0) (iterSz.shift 1))
  let rbIter := compileW (d.map (· + 1)) body (inBuf.shift 1) (envB'.shift 1) iterCur
  let bitCopy : GateTemplate := .repeatLoop rbIter.2.cap (.const 1) (.leaf (.wire ((rbIter.2.shift 1).bitWire (.loopVar
    0))))
  have hBodySzEq : ∀ n k e, rbIter.1.size.eval n (k :: e) = bodySz.eval n e :=
    fun n k e => (hBodyIndep (inBuf.shift 1) (envB'.shift 1) iterCur n (k :: e) e (by simp [BufLayout.shift]) (by
      simp)).1
  have hBodyCapEq : ∀ n k e, rbIter.2.cap.eval n (k :: e) = bodyCap.eval n e :=
    fun n k e => (hBodyIndep (inBuf.shift 1) (envB'.shift 1) iterCur n (k :: e) e (by simp [BufLayout.shift]) (by
      simp)).2
  have hIterSzEq : ∀ n k e, (GateTemplate.seq rbIter.1 bitCopy).size.eval n (k :: e) = iterSz.eval n e :=
    fun n k e => by simp only [bitCopy, GateTemplate.size, iterSz, PolyNatExpr.eval, hBodySzEq, hBodyCapEq, Nat.mul_one]
  have hMaxStep : ∀ k, k ≤ maxCnt.eval x.length env →
      maxEnv (envView (d.map (· + 1)) (k :: env)) ≤ (envB'.shift 1).eval x.length [] := fun k hk => by
    rw [envView_map_succ, maxEnv, noLoopVarsExpr_eval_eq (noLoopVarsExpr_shift he'NL 1) x.length [] (0 :: env),
      PolyNatExpr.eval_shift_one]; simp only [envB', PolyNatExpr.eval, noLoopVarsExpr_eval_eq hEnv x.length env []]
    exact max_le (by omega) (by omega)
  have hrbIterV : rbIter.1.SizeValid :=
    (hIH (inBuf.shift 1) (envB'.shift 1) iterCur acc (0 :: env) (noLoopVarsExpr_shift hCap 1)
      (noLoopVarsExpr_shift he'NL 1) (hMaxStep 0 (Nat.zero_le _))
      (by simpa [iterCur, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hacc)
        hbuf.shift_one).1
  have hIterV : (GateTemplate.seq rbIter.1 bitCopy).SizeValid := ⟨hrbIterV, ⟨trivial, fun _ _ _ => rfl⟩⟩
  let P : ℕ → Word → Prop := fun m z =>
    (∀ j < acc.length, z.getD j false = acc.getD j false) ∧
    ∀ k < m, (evalW body w (k :: envView d env)).length ≤ bodyCap.eval x.length env ∧ ∀ r < bodyCap.eval x.length env,
        z.getD (acc.length + k * iterSz.eval x.length env + bodySz.eval x.length env + r) false =
          (evalW body w (k :: envView d env)).getD r false
  obtain ⟨hwfLoop, hPLoop⟩ := evalGatesAux_repeatLoop_spec (numY := numY) (bs := iterSz)
    (body := .seq rbIter.1 bitCopy) (x := x) (y := y) (env := env) hIterSzEq hIterV
    (maxCnt.eval x.length env) acc P ⟨fun _ _ => rfl, fun _ h => by cases h⟩
    (fun k hk acc_k hlen_k hPk => by
      obtain ⟨_, hwfB, hbufB⟩ := hIH (inBuf.shift 1) (envB'.shift 1) iterCur acc_k (k :: env)
        (noLoopVarsExpr_shift hCap 1) (noLoopVarsExpr_shift he'NL 1) (hMaxStep k (by omega))
        (by simpa [iterCur, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero, hacc] using hlen_k)
        (hbuf.shift_of_prefix (by omega) hPk.1)
      let zB := evalGatesAux y acc_k (rbIter.1.instantiate x (k :: env))
      have hzB : zB.length = acc_k.length + bodySz.eval x.length env := by
        rw [evalGatesAux_length, rbIter.1.instantiate_length hrbIterV, hBodySzEq]
      have hcopy := eval_tplMapLoop (numY := numY) (cap := rbIter.2.cap) (stepSize := .const 1)
        (step := .leaf (.wire ((rbIter.2.shift 1).bitWire (.loopVar 0)))) (x := x) (y := y)
        (acc := zB) (env := k :: env) (fun r => (evalW body w (k :: envView d env)).getD r false)
        trivial (fun _ _ _ => rfl) (by simp [PolyNatExpr.eval]) (fun r hr acc_r hlen_r hpre_r => by
          rcases hbufB with ⟨_, hbLen, _, hbBit⟩
          have hbLen' : rbIter.2.base.eval x.length (k :: env) + 2 * rbIter.2.cap.eval x.length (k :: env) ≤
            zB.length := hbLen
          have hlt : rbIter.2.base.eval x.length (k :: env) + rbIter.2.cap.eval x.length (k :: env) + r <
              acc_r.length := by rw [hlen_r]; omega
          refine ⟨by simp [GateTemplate.instantiate, GatesWf, LeafGate.instantiate, Gate.wf, BufLayout.bitWire,
              BufLayout.shift, PolyNatExpr.eval, hlt], ?_⟩
          simp only [GateTemplate.instantiate, evalGatesAux_singleton, LeafGate.instantiate, evalGate,
            BufLayout.bitWire, BufLayout.shift, PolyNatExpr.eval, PolyNatExpr.eval_shift_one,
            List.getD_cons_zero, Nat.add_sub_cancel, getD_append_singleton_last]
          rw [hpre_r _ (by omega)]; simpa [envView_map_succ] using hbBit r hr)
      refine ⟨gatesWf_seq_of_eval hwfB hcopy.2.1, fun j hj => by
        simp only [GateTemplate.instantiate, evalGatesAux_append]
        rw [hcopy.2.2.2.1 j (by omega), evalGatesAux_getD_prefix y acc_k _ (by omega)]; exact hPk.1 j hj,
        fun t ht => by
          by_cases htk : t < k
          · obtain ⟨hlenT, hgetT⟩ := hPk.2 t htk
            refine ⟨hlenT, fun r hr => ?_⟩
            have hm := Nat.mul_le_mul_right (iterSz.eval x.length env) (by omega : t + 1 ≤ k)
            have h1 : iterSz.eval x.length env = bodySz.eval x.length env + bodyCap.eval x.length env := rfl
            have h2 : (t + 1) * iterSz.eval x.length env = t * iterSz.eval x.length env + iterSz.eval x.length env := by
              ring
            simp only [GateTemplate.instantiate, evalGatesAux_append]
            rw [hcopy.2.2.2.1 _ (by omega), evalGatesAux_getD_prefix y acc_k _ (by omega)]; exact hgetT r hr
          · obtain rfl : t = k := by omega
            refine ⟨by rw [← hBodyCapEq x.length t env]; simpa [envView_map_succ] using hbufB.1, fun r hr => ?_⟩
            simp only [GateTemplate.instantiate, evalGatesAux_append]
            rw [show acc.length + t * iterSz.eval x.length env + bodySz.eval x.length env + r =
                zB.length + (r + 1) * (PolyNatExpr.const 1).eval x.length (t :: env) - 1 by
              rw [hzB, hlen_k]; simp only [PolyNatExpr.eval]; omega]
            exact hcopy.2.2.2.2 r (by rw [hBodyCapEq]; exact hr)⟩)
  let loopTpl := GateTemplate.repeatLoop maxCnt iterSz (.seq rbIter.1 bitCopy)
  let zLoop := evalGatesAux y acc (loopTpl.instantiate x env)
  have hzLoop : zLoop.length = (PolyNatExpr.add cur (.mul maxCnt iterSz)).eval x.length env :=
    eval_seq_len (t := loopTpl) ⟨hIterV, hIterSzEq⟩ hacc (y := y)
  have hbufLoop := hbuf.of_prefix (z := zLoop) (by rw [evalGatesAux_length]; omega) hPLoop.1
  set C0 := cnt.eval w.length (envView d env); set W0 := wid.eval w.length (envView d env)
  have hC0Le : C0 ≤ maxCnt.eval x.length env := polyBound_eval_le_of_buf (e := cnt) hEnv hMaxEnv hbuf
  have hW0Le : W0 ≤ maxWid.eval x.length env := polyBound_eval_le_of_buf (e := wid) hEnv hMaxEnv hbuf
  let C := substLenExpr (.loopVar 0) (cntC.shift 2); let W := substLenExpr (.loopVar 0) (widC.shift 2)
  let iterWire := PolyNatExpr.add (.add (.add (cur.shift 2) (.mul (.div (.loopVar 1) W) (iterSz.shift 2)))
    (bodySz.shift 2)) (.mod (.loopVar 1) W)
  have hbuild := eval_tplBuildBuf_switch (numY := numY) (src := inBuf) (cap := .mul maxCnt maxWid)
    (cur := .add cur (.mul maxCnt iterSz)) (y := y)
    (wOut := (List.range C0).flatMap fun k => fixWidth W0 (evalW body w (k :: envView d env)))
    (.cond (substLenBool (.loopVar 0) ((PolyNatBool.and (.lt (.const 0) (widC.shift 1))
      (.lt (.div (.loopVar 0) (widC.shift 1)) (cntC.shift 1))).shift 1)) (.const true) (.const false))
    (.cond (.and (.and (.lt (.const 0) W) (.lt (.div (.loopVar 1) W) C)) (.lt (.mod (.loopVar 1) W) (bodyCap.shift 2)))
      (.wire iterWire) (.const false))
    hzLoop hbufLoop (by rw [flatMap_fixWidth_len]; exact Nat.mul_le_mul hC0Le hW0Le)
    (fun p L => decide (0 < wid.eval L (envView d env)) && decide (p / wid.eval L (envView d env) < cnt.eval L (envView
      d env)))
    (fun p L => let cL := cnt.eval L (envView d env); let wL := wid.eval L (envView d env)
      if 0 < wL ∧ p / wL < cL ∧ p % wL < bodyCap.eval x.length env then
        zLoop.getD (acc.length + (p / wL) * iterSz.eval x.length env + bodySz.eval x.length env + p % wL) false
          else false)
    (fun p _ => by
      rw [flatMap_fixWidth_len, Bool.eq_iff_iff]; simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨hW, hq⟩ => (Nat.div_lt_iff_lt_mul hW).mp hq, fun hp => ?_⟩
      have hW : 0 < W0 := by by_contra h0; have hEq0 : W0 = 0 := (by omega); rw [hEq0] at hp; simp at hp
      exact ⟨hW, (Nat.div_lt_iff_lt_mul hW).mpr hp⟩)
    (fun p _ => by
      rw [flatMap_fixWidth_getD]
      change (if 0 < W0 ∧ p / W0 < C0 ∧ p % W0 < bodyCap.eval x.length env then
        zLoop.getD (acc.length + p / W0 * iterSz.eval x.length env + bodySz.eval x.length env + p % W0) false
          else false) = _
      by_cases h1 : 0 < W0 ∧ p / W0 < C0
      · obtain ⟨hlenK, hgetK⟩ := hPLoop.2 (p / W0) (by omega)
        by_cases hr : p % W0 < bodyCap.eval x.length env
        · simp only [h1.1, h1.2, hr, and_self, ↓reduceIte]; exact hgetK (p % W0) hr
        · simp only [h1.1, h1.2, hr, and_self, and_false, ↓reduceIte]; symm
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : (evalW body w ((p / W0) :: envView d
            env)).length ≤ p % W0)]
      · simp only [show ¬(0 < W0 ∧ p / W0 < C0 ∧ p % W0 < bodyCap.eval x.length env) from fun h => h1 ⟨h.1, h.2.1⟩, h1,
          ↓reduceIte])
    (fun p _ L _ _ _ _ => by
      simp only [LeafGate.instantiate, eval_substLenBool, PolyNatBool.eval_shift_one, PolyNatBool.eval,
        PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero, cntC, widC, eval_clampExpr]
      cases (decide (0 < wid.eval L (envView d env)) && decide (p / wid.eval L (envView d env) < cnt.eval L (envView d
        env))) <;>
        exact ⟨trivial, rfl⟩)
    (fun p _ L hL z hzl hzpre => by
      set cL := cnt.eval L (envView d env); set wL := wid.eval L (envView d env)
      have hCL : cL ≤ maxCnt.eval x.length env := by
        rw [eval_polyBoundToExpr, PolyNatExpr.eval, noLoopVarsExpr_eval_eq hEnv x.length env []]
        exact cnt.eval_le_polyBound (M := inBuf.cap.eval x.length env + envB.eval x.length []) (by omega) (by omega)
      simp only [C, W, iterWire, cntC, widC, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval,
        eval_substLenExpr, eval_shift_two, List.getD_cons_zero, List.getD_cons_succ, eval_clampExpr]
      by_cases hc : 0 < wL ∧ p / wL < cL ∧ p % wL < bodyCap.eval x.length env
      · have hltZ : cur.eval x.length env + p / wL * iterSz.eval x.length env + bodySz.eval x.length env + p % wL <
          zLoop.length := by
          rw [hzLoop]; simp only [PolyNatExpr.eval]
          have hm := Nat.mul_le_mul_right (iterSz.eval x.length env) (by omega : p / wL + 1 ≤ maxCnt.eval x.length env)
          have h1 : iterSz.eval x.length env = bodySz.eval x.length env + bodyCap.eval x.length env := rfl
          have h2 : (p / wL + 1) * iterSz.eval x.length env = p / wL * iterSz.eval x.length env + iterSz.eval x.length
            env := by ring
          omega
        simp only [show ((decide (0 < wL) && decide (p / wL < cL)) && decide (p % wL < bodyCap.eval x.length env)) =
          true by
          simp [hc.1, hc.2.1, hc.2.2], ↓reduceIte, Gate.wf, evalGate, cL, wL]
        refine ⟨lt_of_lt_of_le hltZ hzl, ?_⟩; rw [hzpre _ hltZ, ← hacc]
        have hc' : 0 < wid.eval L (envView d env) ∧ p / wid.eval L (envView d env) < cnt.eval L (envView d env) ∧
            p % wid.eval L (envView d env) < bodyCap.eval x.length env := hc
        simp only [hc'.1, hc'.2.1, hc'.2.2, and_self, ↓reduceIte]; rfl
      · simp only [show ((decide (0 < wL) && decide (p / wL < cL)) && decide (p % wL < bodyCap.eval x.length env)) =
          false by
          rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff]; simp only [decide_eq_false_iff_not]; tauto,
          Bool.false_eq_true, ↓reduceIte, Gate.wf, evalGate, cL, wL]
        refine ⟨trivial, ?_⟩
        simp only [show ¬(0 < wid.eval L (envView d env) ∧ p / wid.eval L (envView d env) < cnt.eval L (envView d env) ∧
          p % wid.eval L (envView d env) < bodyCap.eval x.length env) from hc, ↓reduceIte])
  refine ⟨⟨⟨hIterV, hIterSzEq⟩, hbuild.1⟩, gatesWf_seq_of_eval hwfLoop hbuild.2.1, ?_⟩
  simp only [compileW, tplEvalNatPred, GateTemplate.instantiate, evalGatesAux_append, evalW]; exact hbuild.2.2
private theorem compileB_forAllIdx_spec {numY : ℕ} {d : Option ℕ} {bnd : PolyNatExpr} {body : BoolProg}
    {inBuf : BufLayout} {envB cur : PolyNatExpr} {x y acc w : Word} {env : List ℕ}
    (hCap : noLoopVarsExpr inBuf.cap) (hEnv : noLoopVarsExpr envB)
    (hMaxEnv : maxEnv (envView d env) ≤ envB.eval x.length [])
    (hacc : acc.length = cur.eval x.length env) (hbuf : BufRepresents inBuf x.length env acc w)
    (hIH : ∀ (inBuf' : BufLayout) (envB' cur' : PolyNatExpr) (acc' : Word) (env' : List ℕ),
      noLoopVarsExpr inBuf'.cap → noLoopVarsExpr envB' →
      maxEnv (envView (d.map (· + 1)) env') ≤ envB'.eval x.length [] →
      acc'.length = cur'.eval x.length env' → BufRepresents inBuf' x.length env' acc' w →
      let tpl := compileB (d.map (· + 1)) body inBuf' envB' cur'
      tpl.SizeValid ∧ GatesWf numY acc'.length (tpl.instantiate x env') ∧
      (evalGatesAux y acc' (tpl.instantiate x env')).getD
        (acc'.length + tpl.size.eval x.length env' - 1) false = evalB body w (envView (d.map (· + 1)) env')) :
    let tpl := compileB d (.forAllIdx bnd body) inBuf envB cur
    tpl.SizeValid ∧ GatesWf numY acc.length (tpl.instantiate x env) ∧
    (evalGatesAux y acc (tpl.instantiate x env)).getD (acc.length + tpl.size.eval x.length env - 1) false =
      evalB (.forAllIdx bnd body) w (envView d env) := by
  let bndC := clampExpr d bnd; let maxBnd := polyBoundToExpr bnd.polyBound (.add inBuf.cap envB)
  let envB' := PolyNatExpr.add envB maxBnd
  have he'NL : noLoopVarsExpr envB' := ⟨hEnv, noLoopVars_polyBoundToExpr bnd.polyBound (show noLoopVarsExpr (.add
    inBuf.cap envB) from ⟨hCap, hEnv⟩)⟩
  obtain ⟨_, hBodyPos, hBodyIndep⟩ := compileB_size_noLoop (d.map (· + 1)) body inBuf envB' (.const 0) hCap he'NL
  let swSz := PolyNatExpr.add (.const 1) (.mul (.add inBuf.cap (.const 1)) (.const 7))
  let bodySz := (compileB (d.map (· + 1)) body inBuf envB' (.const 0)).size; let stepSz := PolyNatExpr.add (.add swSz
    bodySz) (.const 2)
  let bCur := PolyNatExpr.add (.add (cur.shift 1) (.const 1)) (.mul (.loopVar 0) (.add (stepSz.shift 1) (.const 1)))
  let inRng := tplEvalNatPred (inBuf.shift 1) (.lt (.loopVar 0) (bndC.shift 1)) bCur
  let tBody := compileB (d.map (· + 1)) body (inBuf.shift 1) (envB'.shift 1) (.add bCur (swSz.shift 1))
  let iterBody : GateTemplate := .seq (.seq (.seq inRng tBody)
    (.leaf (.not (.sub (.add bCur (swSz.shift 1)) (.const 1)))))
    (.leaf (.or (.add (.add bCur (swSz.shift 1)) (bodySz.shift 1))
      (.sub (.add (.add bCur (swSz.shift 1)) (bodySz.shift 1)) (.const 1))))
  have htBodySz : ∀ n i e, tBody.size.eval n (i :: e) = bodySz.eval n e :=
    fun n i e => hBodyIndep (inBuf.shift 1) (envB'.shift 1) (.add bCur (swSz.shift 1)) n (i :: e) e (by simp
      [BufLayout.shift]) (by simp)
  have hiterSz : ∀ n i e, iterBody.size.eval n (i :: e) = stepSz.eval n e := fun n i e => by
    simp only [iterBody, inRng, tplEvalNatPred, tplSwitchLen, tplFold, GateTemplate.size,
      BufLayout.shift, stepSz, swSz, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, htBodySz]
  have hMaxStep : ∀ i, i ≤ maxBnd.eval x.length env →
      maxEnv (envView (d.map (· + 1)) (i :: env)) ≤ (envB'.shift 1).eval x.length [] := fun i hi => by
    rw [envView_map_succ, maxEnv, noLoopVarsExpr_eval_eq (noLoopVarsExpr_shift he'NL 1) x.length [] (0 :: env),
      PolyNatExpr.eval_shift_one]; simp only [envB', PolyNatExpr.eval, noLoopVarsExpr_eval_eq hEnv x.length env []]
    exact max_le (by omega) (by omega)
  have htBodyV : tBody.SizeValid :=
    let pad := acc ++ List.replicate (1 + swSz.eval x.length env) false
    (hIH (inBuf.shift 1) (envB'.shift 1) (.add bCur (swSz.shift 1)) pad (0 :: env)
      (noLoopVarsExpr_shift hCap 1) (noLoopVarsExpr_shift he'NL 1) (hMaxStep 0 (Nat.zero_le _))
      (by simp [pad, bCur, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, hacc]; omega)
      (hbuf.shift_of_prefix (by simp [pad]) (fun j hj => by simp [pad, List.getD_eq_getElem?_getD,
        List.getElem?_append_left hj]))).1
  have hfold := eval_tplFold (numY := numY) (isOr := false) (bound := maxBnd) (bodySize := stepSz)
    (body := iterBody) (cur := cur) (x := x) (y := y) (acc := acc) (env := env) hacc
    ⟨⟨⟨tplSwitchLen_sizeValid _ _ _, htBodyV⟩, trivial⟩, trivial⟩ hiterSz (by simp [stepSz, swSz, PolyNatExpr.eval])
    (fun i => !(decide (i < bnd.eval w.length (envView d env))) || evalB body w (i :: envView d env))
    (fun i hi acc_i hlen_i hpre => by
      have hbCur : acc_i.length = bCur.eval x.length (i :: env) := by
        simpa [bCur, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero] using hlen_i
      have hbuf_i := hbuf.shift_of_prefix (i := i) (by rw [hlen_i, ← hacc]; omega) hpre
      have hrng := eval_tplEvalNatPred (numY := numY) (inBuf := inBuf.shift 1) (pred := .lt (.loopVar 0) (bndC.shift 1))
        (cur := bCur) (x := x) (y := y) (acc := acc_i) (w := w) (env := i :: env) hbCur hbuf_i
      let zR := evalGatesAux y acc_i (inRng.instantiate x (i :: env))
      have hzR : zR.length = acc_i.length + swSz.eval x.length env := by
        rw [evalGatesAux_length, inRng.instantiate_length hrng.1]
        simp [inRng, tplEvalNatPred, tplSwitchLen, tplFold, GateTemplate.size, BufLayout.shift, swSz, PolyNatExpr.eval]
      have htb := hIH (inBuf.shift 1) (envB'.shift 1) (.add bCur (swSz.shift 1)) zR (i :: env)
        (noLoopVarsExpr_shift hCap 1) (noLoopVarsExpr_shift he'NL 1) (hMaxStep i (by omega))
        (by rw [hzR, hbCur]; simp [PolyNatExpr.eval]) hbuf_i.mono
      let zB := evalGatesAux y zR (tBody.instantiate x (i :: env))
      have hzB : (evalGatesAux y (evalGatesAux y acc_i (inRng.instantiate x (i :: env)))
          (tBody.instantiate x (i :: env))).length =
          acc_i.length + swSz.eval x.length env + bodySz.eval x.length env := by
        rw [evalGatesAux_length, tBody.instantiate_length htBodyV, htBodySz, hzR]
      have hswPos : 1 ≤ swSz.eval x.length env := by simp [swSz, PolyNatExpr.eval]
      have hbp := hBodyPos x.length env
      have hswSh : (swSz.shift 1).eval x.length (i :: env) = swSz.eval x.length env := PolyNatExpr.eval_shift_one ..
      have hbdSh : (bodySz.shift 1).eval x.length (i :: env) = bodySz.eval x.length env := PolyNatExpr.eval_shift_one ..
      refine ⟨gatesWf_seq_of_eval (y := y) (gatesWf_seq_of_eval (y := y) (gatesWf_seq_of_eval (y := y) hrng.2.1 htb.2.1)
        (by simp only [GateTemplate.instantiate, evalGatesAux_append, GatesWf, LeafGate.instantiate,
              Gate.wf, PolyNatExpr.eval, ← hbCur, hswSh, hzB]; exact ⟨by omega, trivial⟩))
        (by simp only [GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton, GatesWf,
              LeafGate.instantiate, Gate.wf, PolyNatExpr.eval, ← hbCur, hswSh, hbdSh, List.length_append,
              List.length_singleton, hzB]; exact ⟨⟨by omega, by omega⟩, trivial⟩), ?_⟩
      simp only [iterBody, GateTemplate.instantiate, evalGatesAux_append, evalGatesAux_singleton,
        LeafGate.instantiate, PolyNatExpr.eval, ← hbCur, hswSh, hbdSh]
      have hvNot : evalGate y zB (Gate.not (acc_i.length + swSz.eval x.length env - 1)) =
          !(decide (i < bnd.eval w.length (envView d env))) := by
        simp only [evalGate]; rw [evalGatesAux_getD_prefix y zR _ (by omega),
          show acc_i.length + swSz.eval x.length env - 1 = acc_i.length + ((inBuf.shift 1).cap.eval x.length (i ::
            env) + 1) * 7 by
            simp [swSz, BufLayout.shift, PolyNatExpr.eval]; omega, hrng.2.2]
        simp [PolyNatBool.eval, PolyNatExpr.eval, bndC, eval_clampExpr]
      change (evalGatesAux y (zB ++ [evalGate y zB (Gate.not (acc_i.length + swSz.eval x.length env - 1))])
        [Gate.or (acc_i.length + swSz.eval x.length env + bodySz.eval x.length env)
          (acc_i.length + swSz.eval x.length env + bodySz.eval x.length env - 1)]).getD
        (acc_i.length + stepSz.eval x.length env - 1) false = _
      have hzBLen : zB.length = acc_i.length + swSz.eval x.length env + bodySz.eval x.length env := hzB
      rw [hvNot, evalGatesAux_singleton, show acc_i.length + stepSz.eval x.length env - 1 = (zB ++ [_]).length by
          simp only [List.length_append, List.length_singleton, hzBLen, stepSz, PolyNatExpr.eval]; omega,
        getD_append_singleton_last]
      change ((zB ++ [!decide (i < bnd.eval w.length (envView d env))]).getD _ false ||
        (zB ++ [!decide (i < bnd.eval w.length (envView d env))]).getD _ false) = _
      rw [show acc_i.length + swSz.eval x.length env + bodySz.eval x.length env = zB.length from hzBLen.symm,
        getD_append_singleton_last, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by omega : zB.length - 1 < zB.length),
        ← List.getD_eq_getElem?_getD,
        show zB.length - 1 = zR.length + tBody.size.eval x.length (i :: env) - 1 by rw [hzBLen, hzR, htBodySz]]
      simpa [envView_map_succ] using congrArg ((!decide (i < bnd.eval w.length (envView d env))) || ·) htb.2.2)
  refine ⟨hfold.1, hfold.2.1, ?_⟩
  have hres := hfold.2.2; simp only [Bool.false_eq_true, ↓reduceIte] at hres
  change (evalGatesAux y acc ((tplFold false maxBnd stepSz iterBody cur).instantiate x env)).getD
    (acc.length + (tplFold false maxBnd stepSz iterBody cur).size.eval x.length env - 1) false =
    (List.range (bnd.eval w.length (envView d env))).all fun i => evalB body w (i :: envView d env)
  rw [show acc.length + (tplFold false maxBnd stepSz iterBody cur).size.eval x.length env - 1 =
      acc.length + maxBnd.eval x.length env * (stepSz.eval x.length env + 1) by
        simp [tplFold, GateTemplate.size, PolyNatExpr.eval]; omega,
    hres, Bool.eq_iff_iff]
  have hbndLe : bnd.eval w.length (envView d env) ≤ maxBnd.eval x.length env := polyBound_eval_le_of_buf (e := bnd) hEnv
    hMaxEnv hbuf
  simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  exact ⟨fun h i hi => (h i (by omega)).resolve_left (not_not.mpr hi),
    fun h i _ => if hi : i < bnd.eval w.length (envView d env) then Or.inr (h i hi) else Or.inl hi⟩

mutual
  /-- Soundness of uniform circuit compilation for `WordProg`: every `WordProg` compiles to a
  `SizeValid`, `GatesWf` `GateTemplate` whose output `BufLayout` faithfully represents
  `evalW p w (envView d env)`. -/
  theorem compileW_spec {numY : ℕ} (d : Option ℕ) (p : WordProg) (inBuf : BufLayout)
      (envB cur : PolyNatExpr) (x y acc w : Word) (env : List ℕ)
      (hCap : noLoopVarsExpr inBuf.cap) (hEnv : noLoopVarsExpr envB)
      (hMaxEnv : maxEnv (envView d env) ≤ envB.eval x.length [])
      (hacc : acc.length = cur.eval x.length env)
      (hbuf : BufRepresents inBuf x.length env acc w) :
      let res := compileW d p inBuf envB cur
      res.1.SizeValid ∧ GatesWf numY acc.length (res.1.instantiate x env) ∧
      BufRepresents res.2 x.length env (evalGatesAux y acc (res.1.instantiate x env))
        (evalW p w (envView d env)) := by
    match p with
    | .id => exact ⟨trivial, trivial, hbuf⟩
    | .const cw =>
      have h := eval_tplConstWord (numY := numY) cw (cur := cur) (x := x) (y := y) (acc := acc) (env := env) hacc
      exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩
    | .append e₁ e₂ =>
      obtain ⟨hv1, hwf1, hb1⟩ := compileW_spec (numY := numY) d e₁ inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      obtain ⟨hv2, hwf2, hb2⟩ := compileW_spec (numY := numY) d e₂ inBuf envB _ x y _ w env hCap hEnv hMaxEnv
        (eval_seq_len hv1 hacc) hbuf.mono
      exact compileW_append_spec hv1 hv2 hacc hwf1 hb1 hwf2 hb2
    | .fst e =>
      obtain ⟨_, hce, _⟩ := compileW_size_noLoop d e inBuf envB cur hCap hEnv
      obtain ⟨hve, hwfe, hbe⟩ := compileW_spec (numY := numY) d e inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      exact compileW_fst_spec hce hve hacc hwfe hbe
    | .snd e =>
      obtain ⟨_, hce, _⟩ := compileW_size_noLoop d e inBuf envB cur hCap hEnv
      obtain ⟨hve, hwfe, hbe⟩ := compileW_spec (numY := numY) d e inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      exact compileW_snd_spec hce hve hacc hwfe hbe
    | .slice pw ps pl =>
      obtain ⟨hvw, hwfw, hbw⟩ := compileW_spec (numY := numY) d pw inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      obtain ⟨hvs, hwfs, hbs⟩ := compileW_spec (numY := numY) d ps inBuf envB _ x y _ w env hCap hEnv hMaxEnv
        (eval_seq_len hvw hacc) hbuf.mono
      obtain ⟨hvl, hwfl, hbl⟩ := compileW_spec (numY := numY) d pl inBuf envB _ x y _ w env hCap hEnv hMaxEnv
        (eval_seq_len hvs (eval_seq_len hvw hacc)) hbuf.mono.mono
      exact compileW_slice_spec hvw hvs hvl hacc hwfw hbw hwfs hbs hwfl hbl
    | .unpad pw =>
      obtain ⟨hvw, hwfw, hbw⟩ := compileW_spec (numY := numY) d pw inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      exact compileW_unpad_spec hvw hacc hwfw hbw
    | .unaryExpr e =>
      let ec := clampExpr d e
      let br : LeafGate :=
        .cond (substLenBool (.loopVar 0) ((PolyNatBool.lt (.loopVar 0) (ec.shift 1)).shift 1)) (.const true) (.const
          false)
      have hbr : ∀ i < (polyBoundToExpr e.polyBound (.add inBuf.cap envB)).eval x.length env,
          ∀ L ≤ inBuf.cap.eval x.length env, ∀ z : Word, acc.length ≤ z.length →
          (∀ j < acc.length, z.getD j false = acc.getD j false) →
          (br.instantiate x (L :: i :: env)).wf numY z.length ∧
          evalGate y z (br.instantiate x (L :: i :: env)) = decide (i < e.eval L (envView d env)) := fun i _ L _ _ _
            _ => by
        simp only [br, ec, LeafGate.instantiate, eval_substLenBool, PolyNatBool.eval_shift_one,
          PolyNatBool.eval, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero, eval_clampExpr]
        cases decide (i < e.eval L (envView d env)) <;> exact ⟨trivial, rfl⟩
      have hbuild := eval_tplBuildBuf_switch (numY := numY) (src := inBuf)
        (cap := polyBoundToExpr e.polyBound (.add inBuf.cap envB)) (cur := cur) (y := y)
        (wOut := List.replicate (e.eval w.length (envView d env)) true) br br hacc hbuf
        (by rw [List.length_replicate]; exact polyBound_eval_le_of_buf hEnv hMaxEnv hbuf)
        (fun i L => decide (i < e.eval L (envView d env))) (fun i L => decide (i < e.eval L (envView d env)))
        (fun _ _ => by simp) (fun i _ => by by_cases hlt : i < e.eval w.length (envView d env) <;>
          simp [hlt, List.getD_eq_getElem?_getD]) hbr hbr
      exact ⟨hbuild.1, hbuild.2.1, by simpa [compileW, tplEvalNatPred, evalW] using hbuild.2.2⟩
    | .natBits W v =>
      let Wc := clampExpr d W; let vc := clampExpr d v
      have hbuild := eval_tplBuildBuf_switch (numY := numY) (src := inBuf)
        (cap := polyBoundToExpr W.polyBound (.add inBuf.cap envB)) (cur := cur) (y := y)
        (wOut := natToBits (W.eval w.length (envView d env)) (v.eval w.length (envView d env)))
        (.cond (substLenBool (.loopVar 0) ((PolyNatBool.lt (.loopVar 0) (Wc.shift 1)).shift 1)) (.const true) (.const
          false))
        (.natBit (substLenExpr (.loopVar 0) (Wc.shift 2)) (substLenExpr (.loopVar 0) (vc.shift 2)) (.loopVar 1))
        hacc hbuf (by rw [natToBits_length]; exact polyBound_eval_le_of_buf hEnv hMaxEnv hbuf)
        (fun i L => decide (i < W.eval L (envView d env)))
        (fun i L => (natToBits (W.eval L (envView d env)) (v.eval L (envView d env))).getD i false)
        (fun _ _ => by simp [natToBits_length]) (fun _ _ => rfl)
        (fun i _ L _ _ _ _ => by
          simp only [Wc, LeafGate.instantiate, eval_substLenBool, PolyNatBool.eval_shift_one,
            PolyNatBool.eval, PolyNatExpr.eval, PolyNatExpr.eval_shift_one, List.getD_cons_zero, eval_clampExpr]
          cases decide (i < W.eval L (envView d env)) <;> exact ⟨trivial, rfl⟩)
        (fun i _ L _ _ _ _ => by
          simp only [Wc, vc, LeafGate.instantiate, eval_substLenExpr, eval_shift_two,
            PolyNatExpr.eval, List.getD_cons_zero, List.getD_cons_succ, eval_clampExpr]
          exact ⟨trivial, rfl⟩)
      exact ⟨hbuild.1, hbuild.2.1, by simpa [compileW, tplEvalNatPred, evalW] using hbuild.2.2⟩
    | .mulUnary a b =>
      obtain ⟨hva, hwfa, hba⟩ := compileW_spec (numY := numY) d a inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      obtain ⟨hvb, hwfb, hbb⟩ := compileW_spec (numY := numY) d b inBuf envB _ x y _ w env hCap hEnv hMaxEnv
        (eval_seq_len hva hacc) hbuf.mono
      exact compileW_mulUnary_spec hva hvb hacc hwfa hba hwfb hbb
    | .ite pc pt pf =>
      obtain ⟨_, hcPos, _⟩ := compileB_size_noLoop d pc inBuf envB cur hCap hEnv
      obtain ⟨hvc, hwfc, hvalc⟩ := compileB_spec (numY := numY) d pc inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      obtain ⟨hvt, hwft, hbt⟩ := compileW_spec (numY := numY) d pt inBuf envB _ x y _ w env hCap hEnv hMaxEnv
        (eval_seq_len hvc hacc) hbuf.mono
      obtain ⟨hvf, hwff, hbf⟩ := compileW_spec (numY := numY) d pf inBuf envB _ x y _ w env hCap hEnv hMaxEnv
        (eval_seq_len hvt (eval_seq_len hvc hacc)) hbuf.mono.mono
      exact compileW_ite_spec (hcPos x.length env) hvc hvt hvf hacc hwfc hvalc hwft hbt hwff hbf
    | .comp pf pg =>
      obtain ⟨_, hcg, _⟩ := compileW_size_noLoop d pg inBuf envB cur hCap hEnv
      obtain ⟨hvg, hwfg, hbg⟩ := compileW_spec (numY := numY) d pg inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      obtain ⟨hvf, hwff, hbf⟩ := compileW_spec (numY := numY) (some 0) pf _ (.const 0) _ x y _ _ env hcg trivial
        (by simp [envView, maxEnv, PolyNatExpr.eval]) (eval_seq_len hvg hacc) hbg
      exact ⟨⟨hvg, hvf⟩, gatesWf_seq_of_eval hwfg hwff,
        by simpa [compileW, GateTemplate.instantiate, evalGatesAux_append, evalW, envView] using hbf⟩
    | .flatMapFixed cnt wid body =>
      exact compileW_flatMap_spec hCap hEnv hMaxEnv hacc hbuf (fun b' e' c' a' env' h1 h2 h3 h4 h5 =>
        compileW_spec (numY := numY) (d.map (· + 1)) body b' e' c' x y a' w env' h1 h2 h3 h4 h5)

  /-- Soundness of uniform circuit compilation for `BoolProg`: every `BoolProg` compiles to a
  `SizeValid`, `GatesWf` `GateTemplate` whose final wire evaluates to `evalB b w (envView d env)`. -/
  theorem compileB_spec {numY : ℕ} (d : Option ℕ) (b : BoolProg) (inBuf : BufLayout)
      (envB cur : PolyNatExpr) (x y acc w : Word) (env : List ℕ)
      (hCap : noLoopVarsExpr inBuf.cap) (hEnv : noLoopVarsExpr envB)
      (hMaxEnv : maxEnv (envView d env) ≤ envB.eval x.length [])
      (hacc : acc.length = cur.eval x.length env) (hbuf : BufRepresents inBuf x.length env acc w) :
      let tpl := compileB d b inBuf envB cur
      tpl.SizeValid ∧ GatesWf numY acc.length (tpl.instantiate x env) ∧
      (evalGatesAux y acc (tpl.instantiate x env)).getD
        (acc.length + tpl.size.eval x.length env - 1) false = evalB b w (envView d env) := by
    match b with
    | .natCmp p =>
      have h := eval_tplEvalNatPred (numY := numY) (inBuf := inBuf) (pred := clampBool d p)
        (cur := cur) (x := x) (y := y) (acc := acc) (w := w) (env := env) hacc hbuf
      refine ⟨h.1, h.2.1, ?_⟩
      rw [show compileB d (.natCmp p) inBuf envB cur = tplEvalNatPred inBuf (clampBool d p) cur from rfl,
        show acc.length + (tplEvalNatPred inBuf (clampBool d p) cur).size.eval x.length env - 1 =
          acc.length + (inBuf.cap.eval x.length env + 1) * 7 by
            simp [tplEvalNatPred, tplSwitchLen, tplFold, GateTemplate.size, PolyNatExpr.eval]; omega,
        h.2.2, eval_clampBool]; rfl
    | .not p =>
      let tp := compileB d p inBuf envB cur
      obtain ⟨_, hpos, _⟩ := compileB_size_noLoop d p inBuf envB cur hCap hEnv
      obtain ⟨hvp, hwfp, hvalp⟩ := compileB_spec (numY := numY) d p inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      have hzp : (evalGatesAux y acc (tp.instantiate x env)).length = acc.length + tp.size.eval x.length env := by
        rw [evalGatesAux_length, tp.instantiate_length hvp]
      have hpos' := hpos x.length env
      refine ⟨⟨hvp, trivial⟩, gatesWf_seq_of_eval (y := y) hwfp (by
        simp only [GateTemplate.instantiate, GatesWf, LeafGate.instantiate, Gate.wf, PolyNatExpr.eval, ← hacc]
        exact ⟨by rw [show (evalGatesAux y acc _).length = _ from hzp]; dsimp only [tp]; omega, trivial⟩), ?_⟩
      simp only [compileB, GateTemplate.instantiate, GateTemplate.size, evalGatesAux_append,
        evalGatesAux_singleton, LeafGate.instantiate, evalGate, PolyNatExpr.eval, ← hacc]
      rw [show acc.length + (tp.size.eval x.length env + 1) - 1 = (evalGatesAux y acc (tp.instantiate x env)).length by
        rw [hzp]; dsimp only [tp]; omega, getD_append_singleton_last, hvalp]; rfl
    | .and p q =>
      let tp := compileB d p inBuf envB cur; let tq := compileB d q inBuf envB (.add cur tp.size)
      obtain ⟨_, hposP, _⟩ := compileB_size_noLoop d p inBuf envB cur hCap hEnv
      obtain ⟨_, hposQ, _⟩ := compileB_size_noLoop d q inBuf envB (.add cur tp.size) hCap hEnv
      obtain ⟨hvp, hwfp, hvalp⟩ := compileB_spec (numY := numY) d p inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      have hzp := eval_seq_len hvp hacc (y := y)
      obtain ⟨hvq, hwfq, hvalq⟩ := compileB_spec (numY := numY) d q inBuf envB (.add cur tp.size) x y _ w env
        hCap hEnv hMaxEnv hzp hbuf.mono
      have hzq : (evalGatesAux y (evalGatesAux y acc (tp.instantiate x env)) (tq.instantiate x env)).length =
          acc.length + tp.size.eval x.length env + tq.size.eval x.length env := by
        rw [evalGatesAux_length, tq.instantiate_length hvq, hzp, PolyNatExpr.eval, hacc]
      have hp1 := hposP x.length env; have hq1 := hposQ x.length env
      refine ⟨⟨⟨hvp, hvq⟩, trivial⟩, gatesWf_seq_of_eval (y := y) (gatesWf_seq_of_eval (y := y) hwfp hwfq) (by
        simp only [GateTemplate.instantiate, evalGatesAux_append, GatesWf, LeafGate.instantiate,
          Gate.wf, PolyNatExpr.eval, ← hacc]
        rw [show (evalGatesAux y (evalGatesAux y acc _) _).length = _ from hzq]
        dsimp only [tp, tq]; exact ⟨⟨by omega, by omega⟩, trivial⟩), ?_⟩
      simp only [compileB, GateTemplate.instantiate, GateTemplate.size, evalGatesAux_append,
        evalGatesAux_singleton, LeafGate.instantiate, evalGate, PolyNatExpr.eval, ← hacc]
      rw [show acc.length + (tp.size.eval x.length env + tq.size.eval x.length env + 1) - 1 =
          (evalGatesAux y (evalGatesAux y acc (tp.instantiate x env)) (tq.instantiate x env)).length by
            rw [hzq]; dsimp only [tp, tq]; omega,
        getD_append_singleton_last,
        evalGatesAux_getD_prefix y (evalGatesAux y acc (tp.instantiate x env)) _
          (by rw [hzp, PolyNatExpr.eval, ← hacc]; omega),
        hvalp, show acc.length + tp.size.eval x.length env + tq.size.eval x.length env - 1 =
          (evalGatesAux y acc (tp.instantiate x env)).length + tq.size.eval x.length env - 1 by
            rw [hzp, PolyNatExpr.eval, ← hacc], hvalq]; rfl
    | .eqWord u v =>
      obtain ⟨hvu, hwfu, hbu⟩ := compileW_spec (numY := numY) d u inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      obtain ⟨hvv, hwfv, hbv⟩ := compileW_spec (numY := numY) d v inBuf envB _ x y _ w env hCap hEnv hMaxEnv
        (eval_seq_len hvu hacc) hbuf.mono
      exact compileB_eqWord_spec hvu hvv hacc hwfu hbu hwfv hbv
    | .leLen u v =>
      obtain ⟨hvu, hwfu, hbu⟩ := compileW_spec (numY := numY) d u inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      obtain ⟨hvv, hwfv, hbv⟩ := compileW_spec (numY := numY) d v inBuf envB _ x y _ w env hCap hEnv hMaxEnv
        (eval_seq_len hvu hacc) hbuf.mono
      exact compileB_leLen_spec hvu hvv hacc hwfu hbu hwfv hbv
    | .bitAtBin pw pidx =>
      obtain ⟨hvw, hwfw, hbw⟩ := compileW_spec (numY := numY) d pw inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      obtain ⟨hvi, hwfi, hbi⟩ := compileW_spec (numY := numY) d pidx inBuf envB _ x y _ w env hCap hEnv hMaxEnv
        (eval_seq_len hvw hacc) hbuf.mono
      exact compileB_bitAtBin_spec hvw hvi hacc hwfw hbw hwfi hbi
    | .isPair pw =>
      let rw_ := compileW d pw inBuf envB cur; obtain ⟨_, hcw, _⟩ := compileW_size_noLoop d pw inBuf envB cur hCap hEnv
      obtain ⟨hvw, hwfw, hbw⟩ := compileW_spec (numY := numY) d pw inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      let zw := evalGatesAux y acc (rw_.1.instantiate x env); have hzw := eval_seq_len hvw hacc (y := y)
      have hfp := eval_tplFoldPairAt (numY := numY) (src := rw_.2) (extra := .const true)
        (cur := .add cur rw_.1.size) (x := x) (y := y) (acc := zw) (w := evalW pw w (envView d env)) (env := env)
        (fun _ => true) hcw hzw hbw (fun _ _ _ _ _ => ⟨trivial, rfl⟩)
      refine ⟨⟨hvw, hfp.1⟩, gatesWf_seq_of_eval hwfw hfp.2.2.2.1, ?_⟩
      simp only [compileB, GateTemplate.instantiate, GateTemplate.size, PolyNatExpr.eval, evalGatesAux_append, evalB]
      change (evalGatesAux y zw ((tplFoldPairAt rw_.2 (.const true) (.add cur rw_.1.size)).instantiate x env)).getD
        (acc.length + (rw_.1.size.eval x.length env +
          (tplFoldPairAt rw_.2 (.const true) (.add cur rw_.1.size)).size.eval x.length env) - 1) false = _
      rw [show acc.length + (rw_.1.size.eval x.length env +
          (tplFoldPairAt rw_.2 (.const true) (.add cur rw_.1.size)).size.eval x.length env) - 1 =
          zw.length + rw_.2.cap.eval x.length env * (2 * rw_.2.cap.eval x.length env + 8) by
            rw [hzw, hfp.2.2.1]; simp only [PolyNatExpr.eval, ← hacc]; dsimp only [rw_]; omega,
        hfp.2.2.2.2, Bool.eq_iff_iff]
      simp only [List.any_eq_true, List.mem_range, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq, Option.isSome_iff_exists]
      have hcapW : (evalW pw w (envView d env)).length ≤ rw_.2.cap.eval x.length env := hbw.1
      exact ⟨fun ⟨k, _, ⟨h1, h2⟩, h3⟩ => let ⟨u, v, hu, _⟩ := (unpairWord_eq_some_iff_isPairAt _ k).mpr ⟨h1, h2, h3⟩
          ⟨(u, v), hu⟩,
        fun ⟨⟨u, v⟩, hu⟩ => let hp := (unpairWord_eq_some_iff_isPairAt _ u.length).mp ⟨u, v, hu, rfl⟩
          ⟨u.length, by have := hp.1; omega, ⟨hp.1, hp.2.1⟩, hp.2.2⟩⟩
    | .comp pb pg =>
      let rg := compileW d pg inBuf envB cur; let tb := compileB (some 0) pb rg.2 (.const 0) (.add cur rg.1.size)
      obtain ⟨_, hcg, _⟩ := compileW_size_noLoop d pg inBuf envB cur hCap hEnv
      obtain ⟨_, hposB, _⟩ := compileB_size_noLoop (some 0) pb rg.2 (.const 0) (.add cur rg.1.size) hcg trivial
      obtain ⟨hvg, hwfg, hbg⟩ := compileW_spec (numY := numY) d pg inBuf envB cur x y acc w env hCap hEnv hMaxEnv hacc
        hbuf
      obtain ⟨hvb, hwfb, hvalb⟩ := compileB_spec (numY := numY) (some 0) pb _ (.const 0) _ x y _ _ env hcg trivial
        (by simp [envView, maxEnv, PolyNatExpr.eval]) (eval_seq_len hvg hacc) hbg
      refine ⟨⟨hvg, hvb⟩, gatesWf_seq_of_eval hwfg hwfb, ?_⟩
      simp only [compileB, GateTemplate.instantiate, GateTemplate.size, PolyNatExpr.eval, evalGatesAux_append, evalB]
      have hp1 := hposB x.length env; have hzg := eval_seq_len hvg hacc (y := y)
      rw [show acc.length + (rg.1.size.eval x.length env + tb.size.eval x.length env) - 1 =
          (evalGatesAux y acc (rg.1.instantiate x env)).length + tb.size.eval x.length env - 1 by
            rw [hzg]; simp only [PolyNatExpr.eval, ← hacc]; dsimp only [rg, tb]; omega]
      simpa [envView] using hvalb
    | .forAllIdx bnd body =>
      exact compileB_forAllIdx_spec hCap hEnv hMaxEnv hacc hbuf (fun b' e' c' a' env' h1 h2 h3 h4 h5 =>
        compileB_spec (numY := numY) (d.map (· + 1)) body b' e' c' x y a' w env' h1 h2 h3 h4 h5)
end

/-! ## Section 5: Wrathall 1976 `QBF_k` / `co-QBF_k` Completeness for ALL `k ≥ 1` -/
private theorem list_snoc_of_ne_nil {α : Type} : ∀ (l : List α), l ≠ [] → ∃ l' x, l = l' ++ [x]
  | [], h => (h rfl).elim
  | [x], _ => ⟨[], x, rfl⟩
  | a :: b :: t, _ =>
    let ⟨l', x, hx⟩ := list_snoc_of_ne_nil (b :: t) (by simp)
    ⟨a :: l', x, by simp [hx]⟩
/-- `WordProg` unpadding the `k` nested witness blocks of `List.foldl pairWord x vs`. -/
def unpadNestedProg : ℕ → WordProg → WordProg
  | 0, w => w
  | m + 1, w => .pair (unpadNestedProg m (.fst w)) (.unpad (.snd w))
private theorem evalW_unpadNestedProg : ∀ (m : ℕ) (w : WordProg) (u x : Word) (vs : List Word) (env : List ℕ),
      vs.length = m → evalW w u env = List.foldl pairWord x vs →
      evalW (unpadNestedProg m w) u env = List.foldl pairWord x (vs.map decodePad)
  | 0, _, _, _, [], _, _, heq => by simpa [unpadNestedProg] using heq
  | 0, _, _, _, _ :: _, _, hlen, _ => by cases hlen
  | m + 1, w, u, x, vs, env, hlen, heq => by
    rcases list_snoc_of_ne_nil vs (by intro h; subst h; cases hlen) with ⟨vs', v, rfl⟩
    have hlen' : vs'.length = m := by simpa using hlen
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at heq
    simp only [unpadNestedProg, evalW_pair, evalW, List.map_append, List.map_cons, List.map_nil,
      List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [heq, sndWord_pairWord]; congr 1
    exact evalW_unpadNestedProg m (.fst w) u x vs' env hlen' (by simp [evalW, heq, fstWord_pairWord])
/-- Padded fixed-length expression `(b.eval n) + 1` for a single quantifier block. -/
def padBlockLenExpr (b : PolyBound) : PolyNatExpr := .add (polyBoundToExpr b .inputLen) (.const 1)
/-- Compile-time total length of `List.foldl pairWord x vs` for `k` padded witness blocks. -/
def rawNestLenExpr : (k : ℕ) → (Fin k → PolyBound) → PolyNatExpr
  | 0, _ => .inputLen
  | m + 1, bs =>
    let lPrev := rawNestLenExpr m (fun i => bs i.castSucc)
    .add (.add (.mul (.const 2) lPrev) (.const 1)) (padBlockLenExpr (bs (Fin.last m)))
/-- Compile-time total `y`-variable count `∑_{j < k} ((bs j).eval n + 1)`. -/
def rawBlockOffsetExpr : (k : ℕ) → (Fin k → PolyBound) → PolyNatExpr
  | 0, _ => .const 0
  | m + 1, bs => .add (rawBlockOffsetExpr m (fun i => bs i.castSucc)) (padBlockLenExpr (bs (Fin.last m)))
private theorem noLoopVars_padBlockLenExpr (b : PolyBound) : noLoopVarsExpr (padBlockLenExpr b) :=
  ⟨noLoopVars_polyBoundToExpr b trivial, trivial⟩
private theorem noLoopVars_rawNestLenExpr : ∀ (k : ℕ) (bs : Fin k → PolyBound), noLoopVarsExpr (rawNestLenExpr k bs)
  | 0, _ => trivial
  | m + 1, _bs => ⟨⟨⟨trivial, noLoopVars_rawNestLenExpr m _⟩, trivial⟩, noLoopVars_padBlockLenExpr _⟩
private theorem noLoopVars_rawBlockOffsetExpr :
    ∀ (k : ℕ) (bs : Fin k → PolyBound), noLoopVarsExpr (rawBlockOffsetExpr k bs)
  | 0, _ => trivial
  | m + 1, _bs => ⟨noLoopVars_rawBlockOffsetExpr m _, noLoopVars_padBlockLenExpr _⟩
/-- `LeafGate` directly reading bit `p` of `List.foldl pairWord x vs` from `x` and `y`. -/
def rawNestBitLeaf : (k : ℕ) → (Fin k → PolyBound) → PolyNatExpr → LeafGate
  | 0, _, p => .xBit p
  | m + 1, bs, p =>
    let lPrev := rawNestLenExpr m (fun i => bs i.castSucc)
    let yOff := rawBlockOffsetExpr m (fun i => bs i.castSucc)
    .cond (.lt p lPrev) (.const true) (.cond (.eq p lPrev) (.const false)
        (.cond (.lt p (.add (.mul (.const 2) lPrev) (.const 1)))
          (rawNestBitLeaf m (fun i => bs i.castSucc) (.sub p (.add lPrev (.const 1))))
          (.yBit (.add yOff (.sub p (.add (.mul (.const 2) lPrev) (.const 1)))))))
/-- Zero-overhead input buffer template emitting `List.foldl pairWord x vs` in `2 * L` gates. -/
def tplRawNestedInput (k : ℕ) (bs : Fin k → PolyBound) : GateTemplate × BufLayout :=
  let L := rawNestLenExpr k bs; let tHas := GateTemplate.repeatLoop L (.const 1) (.leaf (.const true))
  let tBit := GateTemplate.repeatLoop L (.const 1) (.leaf (rawNestBitLeaf k bs (.loopVar 0)))
  (.seq tHas tBit, ⟨.const 0, L⟩)
private theorem pairWord_length (u v : Word) : (pairWord u v).length = 2 * u.length + 1 + v.length := by
  simp [pairWord]; omega
private theorem pairWord_getD (u v : Word) (p : ℕ) : (pairWord u v).getD p false =
      if p < u.length then true
      else if p = u.length then false
      else if p < 2 * u.length + 1 then u.getD (p - (u.length + 1)) false
      else v.getD (p - (2 * u.length + 1)) false := by
  simp only [pairWord, List.getD_eq_getElem?_getD]
  by_cases h1 : p < u.length
  · have hlt : p < (List.replicate u.length true).length := by simpa using h1
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_left hlt]; simp [h1]
  · simp only [h1, ↓reduceIte]
    have hge1 : (List.replicate u.length true).length ≤ p := by simp; omega
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right hge1, List.length_replicate]
    by_cases h2 : p = u.length
    · subst h2; simp
    · simp only [h2, ↓reduceIte]
      have hge2 : ([false] : Word).length ≤ p - u.length := by simp; omega
      rw [List.getElem?_append_right hge2, List.length_singleton]
      have hsub1 : p - u.length - 1 = p - (u.length + 1) := by omega
      rw [hsub1]
      by_cases h3 : p < 2 * u.length + 1
      · simp only [h3, ↓reduceIte]; rw [List.getElem?_append_left (by omega : p - (u.length + 1) < u.length)]
      · simp only [h3, ↓reduceIte]; rw [List.getElem?_append_right (by omega : u.length ≤ p - (u.length + 1))]
        have hsub2 : p - (u.length + 1) - u.length = p - (2 * u.length + 1) := by omega
        rw [hsub2]
private theorem rawNestLen_eval : ∀ (k : ℕ) (bs : Fin k → PolyBound) (x : Word) (vs : List Word) (env : List ℕ),
      vs.length = k →
      (∀ (j : Fin k), (vs.getD j.val []).length = (bs j).eval x.length + 1) →
      (List.foldl pairWord x vs).length = (rawNestLenExpr k bs).eval x.length env
  | 0, _, _, [], _, _, _ => rfl
  | 0, _, _, _ :: _, _, h, _ => by cases h
  | m + 1, bs, x, vs, env, hlen, hvs => by
    rcases list_snoc_of_ne_nil vs (by intro h; subst h; cases hlen) with ⟨vs', v, rfl⟩
    have hlen' : vs'.length = m := by simpa using hlen
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, pairWord_length]
    have ih := rawNestLen_eval m (fun i => bs i.castSucc) x vs' env hlen' (fun j => by
      have hj := hvs j.castSucc
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j.val < vs'.length)] using hj)
    have hv : v.length = (bs (Fin.last m)).eval x.length + 1 := by
      have hm := hvs (Fin.last m)
      simpa [Fin.last, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : vs'.length ≤ m),
        hlen'] using hm
    simp only [rawNestLenExpr, padBlockLenExpr, PolyNatExpr.eval, eval_polyBoundToExpr, ih, hv]
private theorem rawBlockOffset_eval : ∀ (k : ℕ) (bs : Fin k → PolyBound) (n : ℕ) (vs : List Word) (env : List ℕ),
      vs.length = k →
      (∀ (j : Fin k), (vs.getD j.val []).length = (bs j).eval n + 1) →
      vs.flatten.length = (rawBlockOffsetExpr k bs).eval n env
  | 0, _, _, [], _, _, _ => rfl
  | 0, _, _, _ :: _, _, h, _ => by cases h
  | m + 1, bs, n, vs, env, hlen, hvs => by
    rcases list_snoc_of_ne_nil vs (by intro h; subst h; cases hlen) with ⟨vs', v, rfl⟩
    have hlen' : vs'.length = m := by simpa using hlen
    rw [List.flatten_append, List.flatten_singleton, List.length_append]
    have ih := rawBlockOffset_eval m (fun i => bs i.castSucc) n vs' env hlen' (fun j => by
      have hj := hvs j.castSucc
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j.val < vs'.length)] using hj)
    have hv : v.length = (bs (Fin.last m)).eval n + 1 := by
      have hm := hvs (Fin.last m)
      simpa [Fin.last, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : vs'.length ≤ m),
        hlen'] using hm
    simp only [rawBlockOffsetExpr, padBlockLenExpr, PolyNatExpr.eval, eval_polyBoundToExpr, ih, hv]
private theorem eval_rawNestBitLeaf :
    ∀ (k : ℕ) (bs : Fin k → PolyBound) (p : PolyNatExpr) (x yTail acc : Word) (vs : List Word)
      (env : List ℕ) (numY : ℕ),
      vs.length = k →
      (∀ (j : Fin k), (vs.getD j.val []).length = (bs j).eval x.length + 1) →
      (rawBlockOffsetExpr k bs).eval x.length env ≤ numY →
      p.eval x.length env < (rawNestLenExpr k bs).eval x.length env →
      ((rawNestBitLeaf k bs p).instantiate x env).wf numY acc.length ∧
      evalGate (vs.flatten ++ yTail) acc ((rawNestBitLeaf k bs p).instantiate x env) =
        (List.foldl pairWord x vs).getD (p.eval x.length env) false
  | 0, _, p, x, _, _, [], env, _, _, _, _, _ => by simp [rawNestBitLeaf, LeafGate.instantiate, Gate.wf, evalGate]
  | 0, _, _, _, _, _, _ :: _, _, _, h, _, _, _ => by cases h
  | m + 1, bs, p, x, yTail, acc, vs, env, numY, hlen, hvs, hnumY, hpLt => by
    rcases list_snoc_of_ne_nil vs (by intro h; subst h; cases hlen) with ⟨vs', v, rfl⟩
    have hlen' : vs'.length = m := by simpa using hlen
    have hvs' : ∀ j : Fin m, (vs'.getD j.val []).length = (bs j.castSucc).eval x.length + 1 := fun j => by
      have hj := hvs j.castSucc
      simpa [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j.val < vs'.length)] using hj
    have hv : v.length = (bs (Fin.last m)).eval x.length + 1 := by
      have hm := hvs (Fin.last m)
      simpa [Fin.last, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : vs'.length ≤ m),
        hlen'] using hm
    have hLprev := rawNestLen_eval m (fun i => bs i.castSucc) x vs' env hlen' hvs'
    have hYprev := rawBlockOffset_eval m (fun i => bs i.castSucc) x.length vs' env hlen' hvs'
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, pairWord_getD]
    simp only [rawNestBitLeaf, LeafGate.instantiate, PolyNatBool.eval, PolyNatExpr.eval, ← hLprev]
    by_cases h1 : p.eval x.length env < (List.foldl pairWord x vs').length
    · simp [h1, Gate.wf, evalGate]
    · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : p.eval x.length env = (List.foldl pairWord x vs').length
      · simp [h2, Gate.wf, evalGate]
      · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : p.eval x.length env < 2 * (List.foldl pairWord x vs').length + 1
        · simp only [h3, decide_true, ↓reduceIte]
          have hnumY' : (rawBlockOffsetExpr m (fun i => bs i.castSucc)).eval x.length env ≤ numY := by
            simp only [rawBlockOffsetExpr, PolyNatExpr.eval] at hnumY; omega
          have hpLt' : (PolyNatExpr.sub p (.add (rawNestLenExpr m (fun i => bs i.castSucc)) (.const 1))).eval x.length
            env <
              (rawNestLenExpr m (fun i => bs i.castSucc)).eval x.length env := by
            simp only [PolyNatExpr.eval, ← hLprev]; omega
          have ih := eval_rawNestBitLeaf m (fun i => bs i.castSucc)
            (.sub p (.add (rawNestLenExpr m (fun i => bs i.castSucc)) (.const 1)))
            x (v ++ yTail) acc vs' env numY hlen' hvs' hnumY' hpLt'
          simpa [List.flatten_append, List.flatten_singleton, List.append_assoc, PolyNatExpr.eval, ← hLprev] using ih
        · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte, Gate.wf, evalGate]
          simp only [rawNestLenExpr, rawBlockOffsetExpr, padBlockLenExpr, PolyNatExpr.eval,
            eval_polyBoundToExpr] at hpLt hnumY
          refine ⟨by omega, ?_⟩
          have hge : vs'.flatten.length ≤
              vs'.flatten.length + (p.eval x.length env - (2 * (List.foldl pairWord x vs').length + 1)) := by omega
          have hltV : p.eval x.length env - (2 * (List.foldl pairWord x vs').length + 1) < v.length := by omega
          rw [← hYprev, List.flatten_append, List.flatten_singleton, List.append_assoc,
            List.getD_eq_getElem?_getD, List.getElem?_append_right hge, Nat.add_sub_cancel_left,
            List.getElem?_append_left hltV, ← List.getD_eq_getElem?_getD]
private theorem eval_tplRawNestedInput (k : ℕ) (bs : Fin k → PolyBound) (x : Word) (vs : List Word)
    (hvsLen : vs.length = k)
    (hvsBnd : ∀ (j : Fin k), (vs.getD j.val []).length = (bs j).eval x.length + 1) :
    let res := tplRawNestedInput k bs; let numY := (rawBlockOffsetExpr k bs).eval x.length []
    res.1.SizeValid ∧
    GatesWf numY 0 (res.1.instantiate x []) ∧
    BufRepresents res.2 x.length [] (evalGatesAux vs.flatten [] (res.1.instantiate x []))
      (List.foldl pairWord x vs) := by
  set L := rawNestLenExpr k bs; set numY := (rawBlockOffsetExpr k bs).eval x.length []
  have hL : (List.foldl pairWord x vs).length = L.eval x.length [] :=
    rawNestLen_eval k bs x vs [] hvsLen hvsBnd
  have h1 := eval_tplMapLoop (numY := numY) (cap := L) (stepSize := .const 1)
    (step := .leaf (.const true)) (x := x) (y := vs.flatten) (acc := []) (env := []) (fun _ => true)
    trivial (fun _ _ _ => rfl) (by simp [PolyNatExpr.eval]) (fun _ _ _ _ _ => by
      simp [GateTemplate.instantiate, GatesWf, LeafGate.instantiate, Gate.wf, evalGatesAux_singleton,
        evalGate, PolyNatExpr.eval])
  set z1 := evalGatesAux vs.flatten [] ((GateTemplate.repeatLoop L (.const 1) (.leaf (.const true))).instantiate x [])
  have hz1 : z1.length = L.eval x.length [] := by simpa [PolyNatExpr.eval] using h1.2.2.1
  have h2 := eval_tplMapLoop (numY := numY) (cap := L) (stepSize := .const 1)
    (step := .leaf (rawNestBitLeaf k bs (.loopVar 0))) (x := x) (y := vs.flatten) (acc := z1) (env := [])
    (fun i => (List.foldl pairWord x vs).getD i false) trivial (fun _ _ _ => rfl)
    (by simp [PolyNatExpr.eval]) (fun i hi acc_i _ _ => by
      have hleaf := eval_rawNestBitLeaf k bs (.loopVar 0) x [] acc_i vs [i] numY hvsLen hvsBnd
        (by rw [noLoopVarsExpr_eval_eq (noLoopVars_rawBlockOffsetExpr k bs) x.length [i] []])
        (by rw [noLoopVarsExpr_eval_eq (noLoopVars_rawNestLenExpr k bs) x.length [i] []]; exact hi)
      simp only [List.append_nil, PolyNatExpr.eval, List.getD_cons_zero] at hleaf; refine ⟨⟨hleaf.1, trivial⟩, ?_⟩
      simp only [GateTemplate.instantiate, evalGatesAux_singleton, PolyNatExpr.eval,
        Nat.add_sub_cancel, getD_append_singleton_last]
      exact hleaf.2)
  refine ⟨⟨h1.1, h2.1⟩, gatesWf_seq_of_eval (y := vs.flatten) h1.2.1 h2.2.1, ?_⟩
  have hinst : (tplRawNestedInput k bs).1.instantiate x [] =
      (GateTemplate.repeatLoop L (.const 1) (.leaf (.const true))).instantiate x [] ++
      (GateTemplate.repeatLoop L (.const 1) (.leaf (rawNestBitLeaf k bs (.loopVar 0)))).instantiate x [] := rfl
  rw [hinst, evalGatesAux_append]; simp only [tplRawNestedInput, BufRepresents, PolyNatExpr.eval, Nat.zero_add]
  refine ⟨by rw [hL], ?_, fun j hj => ?_, fun j hj => ?_⟩
  · have hlen2 := h2.2.2.1; simp only [PolyNatExpr.eval, hz1, Nat.mul_one] at hlen2
    change 2 * L.eval x.length [] ≤ _; rw [hlen2]; omega
  · have hj' : j < z1.length := by rw [hz1]; exact hj
    rw [h2.2.2.2.1 j hj']; have hget1 := h1.2.2.2.2 j hj
    simp only [PolyNatExpr.eval, List.length_nil, Nat.zero_add, Nat.mul_one, Nat.add_sub_cancel] at hget1
    rw [hget1]; simp [show j < (List.foldl pairWord x vs).length by omega]
  · have hget2 := h2.2.2.2.2 j hj; simp only [PolyNatExpr.eval, hz1, Nat.mul_one] at hget2
    change (evalGatesAux vs.flatten z1 _).getD (L.eval x.length [] + j) false = _
    rw [show L.eval x.length [] + j = L.eval x.length [] + (j + 1) - 1 by omega]
    exact hget2
/-- Complete compiled circuit template for a `k`-alternating verifier `M` on `bs`. -/
def compileQBFkCircuitTpl (k : ℕ) (bs : Fin k → PolyBound) (M : PolyTimeMachine) : GateTemplate :=
  let inp := tplRawNestedInput k bs; let rawProg : BoolProg := .comp M.prog (unpadNestedProg k .id)
  .seq inp.1 (compileB (some 0) rawProg inp.2 (.const 0) inp.1.size)
/-- Soundness of `compileQBFkCircuitTpl`: compiles `M` on `k` padded blocks into a well-formed circuit. -/
theorem compileQBFkCircuitTpl_spec (k : ℕ) (bs : Fin k → PolyBound) (M : PolyTimeMachine)
    (x : Word) (vs : List Word) (hvsLen : vs.length = k)
    (hvsBnd : ∀ (j : Fin k), (vs.getD j.val []).length = (bs j).eval x.length + 1) :
    let t := compileQBFkCircuitTpl k bs M; let numY := (rawBlockOffsetExpr k bs).eval x.length []
    t.SizeValid ∧ noLoopVarsExpr t.size ∧ 1 ≤ t.size.eval x.length [] ∧ GatesWf numY 0 (t.instantiate x []) ∧
    evalCircuit vs.flatten (t.instantiate x []) = evalB M.prog (List.foldl pairWord x (vs.map decodePad)) [] := by
  set inp := tplRawNestedInput k bs; set rawProg : BoolProg := .comp M.prog (unpadNestedProg k .id)
  have hIn := eval_tplRawNestedInput k bs x vs hvsLen hvsBnd
  have hCapIn : noLoopVarsExpr inp.2.cap := noLoopVars_rawNestLenExpr k bs
  obtain ⟨hSzNL, hSzPos, _⟩ := compileB_size_noLoop (some 0) rawProg inp.2 (.const 0) inp.1.size hCapIn trivial
  have hInSzNL : noLoopVarsExpr inp.1.size :=
    ⟨⟨noLoopVars_rawNestLenExpr k bs, trivial⟩, ⟨noLoopVars_rawNestLenExpr k bs, trivial⟩⟩
  have hlenIn : (evalGatesAux vs.flatten [] (inp.1.instantiate x [])).length = inp.1.size.eval x.length [] := by
    rw [evalGatesAux_length, inp.1.instantiate_length hIn.1]; simp
  obtain ⟨hvB, hwfB, hvalB⟩ := compileB_spec (numY := (rawBlockOffsetExpr k bs).eval x.length [])
    (some 0) rawProg inp.2 (.const 0) inp.1.size x vs.flatten
    (evalGatesAux vs.flatten [] (inp.1.instantiate x [])) (List.foldl pairWord x vs) []
    hCapIn trivial (by simp [envView, maxEnv, PolyNatExpr.eval]) hlenIn hIn.2.2
  have hPosB := hSzPos x.length []
  refine ⟨⟨hIn.1, hvB⟩, ⟨hInSzNL, hSzNL⟩, by
    change 1 ≤ (inp.1.size.add (compileB (some 0) rawProg inp.2 (.const 0) inp.1.size).size).eval x.length []
    simp only [PolyNatExpr.eval]; omega,
    gatesWf_seq_of_eval (y := vs.flatten) hIn.2.1 hwfB, ?_⟩
  simp only [compileQBFkCircuitTpl, evalCircuit, evalGates, GateTemplate.instantiate, evalGatesAux_append]
  rw [List.length_append, inp.1.instantiate_length hIn.1,
    (compileB (some 0) rawProg inp.2 (.const 0) inp.1.size).instantiate_length hvB, ← hlenIn, hvalB]
  simp only [rawProg, evalB, envView, List.take_zero]; rw [evalW_unpadNestedProg k .id _ x vs [] hvsLen rfl]
/-- Block-length expression `blockLenExpr j`: padded witness size, with the last block `k - 1`
absorbing all `G(|x|)` Tseitin gate wires (`0` extra quantifier alternations!). -/
def qbfkBlockLenExpr (k : ℕ) (bs : Fin k → PolyBound) (G : PolyNatExpr) (j : Fin k) : PolyNatExpr :=
  if j.val + 1 = k then .add (padBlockLenExpr (bs j)) G else padBlockLenExpr (bs j)
/-- Concrete `QBFkInst k` produced by Wrathall's reduction from `(bs, M)` on input `x`.
Set `dualOut = false` for `Σ_k^P → QBF_k` and `dualOut = true` for `Π_k^P → co-QBF_k`. -/
def compileQBFkInst (k : ℕ) (bs : Fin k → PolyBound) (M : PolyTimeMachine) (dualOut : Bool) (x : Word) : QBFkInst k :=
  let t := compileQBFkCircuitTpl k bs M; let gs := t.instantiate x []
  let numY := (rawBlockOffsetExpr k bs).eval x.length []; let G := t.size.eval x.length []
  let W := Nat.size (numY + G) + 1; let useDNF : Bool := (k % 2 == 0) ^^ dualOut
  let mat := if useDNF then tseitinUnivDNF3 numY gs else tseitinExistCNF3 numY gs
  ⟨fun j => (qbfkBlockLenExpr k bs t.size j).eval x.length [], W, mat⟩
/-- `WordProg` encoding `Fin k → PolyNatExpr` block lengths via nested `WordProg.pair`. -/
def encodeBlockLensProg : (k : ℕ) → (Fin k → PolyNatExpr) → WordProg
  | 0, _ => .const []
  | m + 1, bs => .pair (.unaryExpr (bs 0)) (encodeBlockLensProg m (fun i => bs i.succ))
private theorem evalW_encodeBlockLensProg : ∀ (k : ℕ) (bs : Fin k → PolyNatExpr) (x : Word),
      evalW (encodeBlockLensProg k bs) x [] = encodeBlockLens k (fun j => (bs j).eval x.length [])
  | 0, _, _ => rfl
  | m + 1, bs, x => by simp only [encodeBlockLensProg, encodeBlockLens, evalW_pair, evalW, evalW_encodeBlockLensProg]
/-- Pure `WordProg` emitting `encodeQBFk k (compileQBFkInst k bs M dualOut x)` in polynomial time. -/
def compileQBFkProg (k : ℕ) (bs : Fin k → PolyBound) (M : PolyTimeMachine) (dualOut : Bool) : WordProg :=
  let t := compileQBFkCircuitTpl k bs M; let Y := rawBlockOffsetExpr k bs; let G := t.size
  let W : PolyNatExpr := .add (.bitLen (.add Y G)) (.const 1); let useDNF : Bool := (k % 2 == 0) ^^ dualOut
  let hdr := WordProg.pair (encodeBlockLensProg k (qbfkBlockLenExpr k bs G)) (.unaryExpr W)
  let outVar : PolyNatExpr := .add Y (.sub G (.const 1))
  let matW := WordProg.append (t.emitTseitin useDNF Y (.const 0) W)
    (emitClause3Prog W outVar outVar outVar true true true)
  let body := WordProg.pair (.unaryExpr (.add (.mul (.const 3) G) (.const 1))) matW
  .pair hdr body
/-- Exact bit-for-bit soundness of `compileQBFkProg`: its `WordProg` output equals
`encodeQBFk k (compileQBFkInst k bs M dualOut x)`. -/
theorem evalW_compileQBFkProg (k : ℕ) (bs : Fin k → PolyBound) (M : PolyTimeMachine) (dualOut : Bool) (x : Word) :
    evalW (compileQBFkProg k bs M dualOut) x [] = encodeQBFk k (compileQBFkInst k bs M dualOut x) := by
  let vs0 : List Word := (List.finRange k).map fun j => List.replicate ((bs j).eval x.length + 1) false
  have hvsLen : vs0.length = k := by simp [vs0]
  have hvsBnd : ∀ j : Fin k, (vs0.getD j.val []).length = (bs j).eval x.length + 1 := fun j => by
    simp [vs0, List.getD_eq_getElem?_getD]
  have hspec := compileQBFkCircuitTpl_spec k bs M x vs0 hvsLen hvsBnd; let t := compileQBFkCircuitTpl k bs M
  let Y := rawBlockOffsetExpr k bs; let G := t.size; let W : PolyNatExpr := .add (.bitLen (.add Y G)) (.const 1)
  let useDNF : Bool := (k % 2 == 0) ^^ dualOut
  have htLen : (t.instantiate x []).length = G.eval x.length [] := t.instantiate_length hspec.1 x []
  have hts := evalW_emitTseitin useDNF t hspec.1 Y (.const 0) W x []; simp only [PolyNatExpr.eval] at hts
  have hmatLen : (if useDNF then tseitinUnivDNF3 (Y.eval x.length []) (t.instantiate x [])
      else tseitinExistCNF3 (Y.eval x.length []) (t.instantiate x [])).length =
      3 * G.eval x.length [] + 1 := by
    cases useDNF <;> simp [tseitinUnivDNF3, tseitinExistCNF3, tseitinValidCNF3, tseitinValidAux_length, htLen]
  simp only [compileQBFkProg, compileQBFkInst, encodeQBFk, evalW_pair, evalW_encodeBlockLensProg,
    evalW, PolyNatExpr.eval]
  congr 1; congr 1
  · rw [hmatLen]
  · change evalW (t.emitTseitin useDNF Y (.const 0) W) x [] ++ _ = _; rw [hts]
    have hout : evalW (emitClause3Prog W (.add Y (.sub G (.const 1))) (.add Y (.sub G (.const 1)))
        (.add Y (.sub G (.const 1))) true true true) x [] =
        encodeClause3 (W.eval x.length []) (mkUnit3 ⟨Y.eval x.length [] + ((t.instantiate x []).length - 1),
          true⟩) := by
      simp [emitClause3Prog, emitLitProg, encodeClause3, encodeLit, mkUnit3, evalW_cons, evalW,
        PolyNatExpr.eval, htLen]
    rw [hout]
    cases hU : ((k % 2 == 0) ^^ dualOut)
    · simp only [useDNF, hU, Bool.false_eq_true, ↓reduceIte, tseitinExistCNF3, tseitinValidCNF3,
        encodeMatrix, List.flatMap_append, List.flatMap_singleton, W, Y, G, t, PolyNatExpr.eval]
    · simp only [useDNF, hU, ↓reduceIte, tseitinUnivDNF3, tseitinValidCNF3,
        encodeMatrix, List.flatMap_append, List.flatMap_singleton, W, Y, G, t, PolyNatExpr.eval]
private theorem gateClauses3_bounded {numY base w W : ℕ} {g : Gate}
    (hwf : g.wf numY (base + w)) (hBnd : numY + base + w + 1 ≤ 2 ^ W) :
    ∀ c ∈ gateClauses3 numY (base + w) g, c.l₁.varIdx < 2 ^ W ∧ c.l₂.varIdx < 2 ^ W ∧ c.l₃.varIdx < 2 ^ W := by
  intro c hc; cases g <;> simp only [Gate.wf] at hwf <;> simp [gateClauses3, mkUnit3, mkBin3] at hc
  · subst hc; simp; omega
  all_goals (rcases hc with rfl | rfl | rfl <;> exact ⟨by simp; omega, by simp; omega, by simp; omega⟩)
private theorem tseitinValidAux_bounded : ∀ (numY base W : ℕ) (gs : List Gate),
      GatesWf numY base gs → numY + base + gs.length ≤ 2 ^ W →
      ∀ c ∈ tseitinValidAux numY base gs, c.l₁.varIdx < 2 ^ W ∧ c.l₂.varIdx < 2 ^ W ∧ c.l₃.varIdx < 2 ^ W
  | _, _, _, [], _, _, _, hc => by simp [tseitinValidAux] at hc
  | numY, base, W, g :: gs, ⟨hwfg, hwfgs⟩, hBnd, c, hc => by
    simp only [tseitinValidAux, List.mem_append] at hc
    rcases hc with hc1 | hc2
    · exact gateClauses3_bounded (w := 0) (by simpa using hwfg) (by simp at hBnd; omega) c hc1
    · exact tseitinValidAux_bounded numY (base + 1) W gs hwfgs (by simp at hBnd; omega) c hc2
/-- Every compiled `QBFkInst` produced by `compileQBFkInst` satisfies `BoundedVars`. -/
theorem compileQBFkInst_bounded (k : ℕ) (bs : Fin k → PolyBound) (M : PolyTimeMachine) (dualOut : Bool) (x : Word) :
    (compileQBFkInst k bs M dualOut x).BoundedVars := by
  let vs0 : List Word := (List.finRange k).map fun j => List.replicate ((bs j).eval x.length + 1) false
  have hspec := compileQBFkCircuitTpl_spec k bs M x vs0 (by simp [vs0]) (fun j => by
    simp [vs0, List.getD_eq_getElem?_getD])
  set t := compileQBFkCircuitTpl k bs M; set numY := (rawBlockOffsetExpr k bs).eval x.length []
  set G := t.size.eval x.length []; set W := Nat.size (numY + G) + 1
  have htLen : (t.instantiate x []).length = G := t.instantiate_length hspec.1 x []
  have htLen' : ((compileQBFkCircuitTpl k bs M).instantiate x []).length = G := htLen
  have hPow : numY + G < 2 ^ W := by
    have h1 : numY + G < 2 ^ Nat.size (numY + G) := Nat.size_le.mp (Nat.le_refl _)
    have h2 : 2 ^ Nat.size (numY + G) ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) (by omega); omega
  have hvalB := tseitinValidAux_bounded numY 0 W (t.instantiate x []) hspec.2.2.2.1 (by omega); intro c hc
  simp only [compileQBFkInst] at hc ⊢; change c.l₁.varIdx < 2 ^ W ∧ c.l₂.varIdx < 2 ^ W ∧ c.l₃.varIdx < 2 ^ W
  cases hU : ((k % 2 == 0) ^^ dualOut)
  · simp only [hU, Bool.false_eq_true, ↓reduceIte, tseitinExistCNF3, tseitinValidCNF3,
      List.mem_append, List.mem_singleton] at hc
    rcases hc with hc1 | rfl
    · exact hvalB c hc1
    · simp only [mkUnit3]; exact ⟨by omega, by omega, by omega⟩
  · simp only [hU, ↓reduceIte, tseitinUnivDNF3, tseitinValidCNF3, List.mem_append, List.mem_map,
      List.mem_singleton] at hc
    rcases hc with ⟨c', hc', rfl⟩ | rfl
    · simpa [Clause3.neg, Literal.neg] using hvalB c' hc'
    · simp only [mkUnit3]; exact ⟨by omega, by omega, by omega⟩
/-- Inductive alignment between `evalAltQuantAux` (with `≤ bs j` variable-length words) and
`evalQBFBlocksProp` (with fixed-length padded blocks plus Tseitin wires absorbed in block `k - 1`). -/
private theorem evalAltQuantAux_iff_evalQBFBlocksProp :
    ∀ (m : ℕ) (_hm : 1 ≤ m) (ex : Bool) (baseLen : ℕ) (bs : Fin m → PolyBound)
      (gsLen : ℕ) (mat : Word → Bool) (R : Word → Bool) (accW accY : Word) (useDNF : Bool)
      (_hDNF : useDNF = ((m % 2 == 0) ^^ !ex))
      (_hLeaf : ∀ (vs : List Word), vs.length = m →
        (∀ j : Fin m, (vs.getD j.val []).length = (bs j).eval baseLen + 1) →
        (R (List.foldl pairWord accW (vs.map decodePad)) = true ↔
          if useDNF then ∀ z : Word, z.length = gsLen → mat (accY ++ vs.flatten ++ z) = true
          else ∃ z : Word, z.length = gsLen ∧ mat (accY ++ vs.flatten ++ z) = true)),
      evalAltQuantAux baseLen m ex bs R accW ↔ evalQBFBlocksProp m ex
          (fun j => if j.val + 1 = m then (bs j).eval baseLen + 1 + gsLen else (bs j).eval baseLen + 1) mat accY
  | 0, hm, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, _, ex, baseLen, bs, gsLen, mat, R, accW, accY, useDNF, hDNF, hLeaf => by
    have h1 : ∀ (v : Word), v.length = (bs 0).eval baseLen + 1 →
        ∀ j : Fin 1, ([v].getD j.val []).length = (bs j).eval baseLen + 1 := fun v hv j => by
      have hj : j = 0 := Subsingleton.elim j 0; subst hj; simpa using hv
    have hD : useDNF = !ex := by cases ex <;> simpa using hDNF
    subst hD; cases ex <;>
      simp only [evalAltQuantAux, evalQBFBlocksProp, Fin.isValue, Fin.val_zero, Nat.zero_add, ↓reduceIte]
    · rw [forall_le_iff_forall_pad]
      refine ⟨fun h yz hyz => ?_, fun h v hv => (hLeaf [v] rfl (h1 v hv)).mpr fun z hz => by
        simpa [List.append_assoc] using h (v ++ z) (by simp [hv, hz])⟩
      have hl1 : (yz.take ((bs 0).eval baseLen + 1)).length = (bs 0).eval baseLen + 1 := by rw [List.length_take]; omega
      simpa [List.append_assoc, List.take_append_drop] using
        (hLeaf _ rfl (h1 _ hl1)).mp (h _ hl1) (yz.drop ((bs 0).eval baseLen + 1)) (by rw [List.length_drop]; omega)
    · rw [exists_le_iff_exists_pad]
      refine ⟨fun ⟨v, hv, hR⟩ => let ⟨z, hz, hm⟩ := (hLeaf [v] rfl (h1 v hv)).mp hR
          ⟨v ++ z, by simp [hv, hz], by simpa [List.append_assoc] using hm⟩, fun ⟨yz, hyz, hm⟩ => ?_⟩
      have hl1 : (yz.take ((bs 0).eval baseLen + 1)).length = (bs 0).eval baseLen + 1 := by rw [List.length_take]; omega
      exact ⟨_, hl1, (hLeaf _ rfl (h1 _ hl1)).mpr ⟨yz.drop ((bs 0).eval baseLen + 1),
        by rw [List.length_drop]; omega, by simpa [List.append_assoc, List.take_append_drop] using hm⟩⟩
  | m + 2, _, ex, baseLen, bs, gsLen, mat, R, accW, accY, useDNF, hDNF, hLeaf => by
    have hDNF' : useDNF = (((m + 1) % 2 == 0) ^^ !(!ex)) := by
      rw [hDNF, Bool.not_not, show (m + 2) % 2 = m % 2 by omega,
        show (m + 1) % 2 = if m % 2 = 0 then 1 else 0 by split_ifs <;> omega]
      by_cases hm : m % 2 = 0 <;> cases ex <;> simp [hm]
    have hstep : ∀ v : Word, v.length = (bs 0).eval baseLen + 1 →
        (evalAltQuantAux baseLen (m + 1) (!ex) (fun i => bs i.succ) R (pairWord accW (decodePad v)) ↔
          evalQBFBlocksProp (m + 1) (!ex) (fun i => if i.val + 1 = m + 1 then (bs i.succ).eval baseLen + 1 + gsLen
              else (bs i.succ).eval baseLen + 1) mat (accY ++ v)) := fun v hv =>
      evalAltQuantAux_iff_evalQBFBlocksProp (m + 1) (by omega) (!ex) baseLen (fun i => bs i.succ)
        gsLen mat R (pairWord accW (decodePad v)) (accY ++ v) useDNF hDNF' (fun vs hlen hvs => by
          simpa [List.flatten_cons, List.append_assoc] using hLeaf (v :: vs) (by simp [hlen])
            (fun j => Fin.cases (by simpa using hv) (fun i => by simpa using hvs i) j))
    have hsucc : (fun i : Fin (m + 1) =>
        if i.succ.val + 1 = m + 2 then (bs i.succ).eval baseLen + 1 + gsLen else (bs i.succ).eval baseLen + 1) =
        (fun i : Fin (m + 1) =>
        if i.val + 1 = m + 1 then (bs i.succ).eval baseLen + 1 + gsLen else (bs i.succ).eval baseLen + 1) := by
      funext i; simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    cases ex <;> (conv_lhs => unfold evalAltQuantAux) <;> (conv_rhs => unfold evalQBFBlocksProp) <;>
      simp only [show ¬((0 : Fin (m + 2)).val + 1 = m + 2) by simp, ↓reduceIte, hsucc]
    · rw [forall_le_iff_forall_pad]; exact forall_congr' fun v => imp_congr_right fun hv => hstep v hv
    · rw [exists_le_iff_exists_pad]; exact exists_congr fun v => and_congr_right fun hv => hstep v hv
/-- Shared `≤_m^p`-hardness for both `Σ_k^P → QBF_k` (`startEx = true`) and `Π_k^P → co-QBF_k` (`startEx = false`). -/
private theorem quantLevel_reduces_to_qbfk (k : ℕ) (hk : 1 ≤ k) (startEx : Bool) {L : Lang}
    (hL : InQuantLevel k startEx L) : PolyTimeReducible L (if startEx then QBFkLang k else coQBFkLang k) := by
  obtain ⟨bs, M, hM⟩ := inQuantLevel_to_flat k startEx hL; refine ⟨⟨compileQBFkProg k bs M (!startEx)⟩, fun x => ?_⟩
  rw [Bool.eq_iff_iff]; set t := compileQBFkCircuitTpl k bs M; set gs := t.instantiate x []
  set numY := (rawBlockOffsetExpr k bs).eval x.length []; set G := t.size.eval x.length []
  let useDNF : Bool := (k % 2 == 0) ^^ (!startEx)
  have hblk : (compileQBFkInst k bs M (!startEx) x).blockLens =
      (fun j : Fin k => if j.val + 1 = k then (bs j).eval x.length + 1 + G else (bs j).eval x.length + 1) := by
    funext j; simp only [compileQBFkInst, qbfkBlockLenExpr]
    split_ifs <;> simp [padBlockLenExpr, PolyNatExpr.eval, eval_polyBoundToExpr, G, t]
  have hmatEq : (if startEx then qbfkMatrixEval k (compileQBFkInst k bs M (!startEx) x).matrix
        else coQBFkMatrixEval k (compileQBFkInst k bs M (!startEx) x).matrix) =
      if useDNF then fun a => evalDNF3 a (tseitinUnivDNF3 numY gs)
      else fun a => evalCNF3 a (tseitinExistCNF3 numY gs) := by
    funext a; cases startEx <;> simp only [compileQBFkInst, qbfkMatrixEval, coQBFkMatrixEval, useDNF, Bool.not_true,
      Bool.not_false, Bool.bne_false, Bool.bne_true, ↓reduceIte, Bool.false_eq_true] <;>
      (by_cases hodd : k % 2 = 1; · simp only [hodd, ↓reduceIte, beq_iff_eq]; rfl
       · simp only [show k % 2 = 0 by omega, ↓reduceIte, beq_iff_eq]; rfl)
  have hAlign := evalAltQuantAux_iff_evalQBFBlocksProp k hk startEx x.length bs G
    (if startEx then qbfkMatrixEval k (compileQBFkInst k bs M (!startEx) x).matrix
      else coQBFkMatrixEval k (compileQBFkInst k bs M (!startEx) x).matrix)
    M.run x [] useDNF rfl (fun vs hvsLen hvsBnd => by
      have hspec := compileQBFkCircuitTpl_spec k bs M x vs hvsLen hvsBnd
      have hyLen : vs.flatten.length = numY := rawBlockOffset_eval k bs x.length vs [] hvsLen hvsBnd
      have hgsLen : ((compileQBFkCircuitTpl k bs M).instantiate x []).length = G := t.instantiate_length hspec.1 x []
      change evalB M.prog (List.foldl pairWord x (vs.map decodePad)) [] = true ↔ _; rw [← hspec.2.2.2.2, hmatEq]
      cases hU : useDNF
      · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
        rw [← hgsLen]; exact evalCircuit_iff_exists_tseitinCNF3 hyLen hspec.2.2.2.1
      · simp only [↓reduceIte, List.nil_append]
        rw [← hgsLen]; exact evalCircuit_iff_forall_tseitinDNF3 hyLen hspec.2.2.2.1)
  cases startEx <;> simp only [PolyTimeTransducer.run, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
    Bool.not_true, evalW_compileQBFkProg, QBFkLang, coQBFkLang, evalQBFk, evalCoQBFk, hM x, evalAltQuant]
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at hblk hAlign
    rw [decodeQBFk_encodeQBFk (compileQBFkInst_bounded k bs M true x)]; simp only [evalQBFBlocksBool_eq_true_iff, hblk]
    exact hAlign
  · simp only [↓reduceIte, Bool.not_true] at hblk hAlign
    rw [decodeQBFk_encodeQBFk (compileQBFkInst_bounded k bs M false x)]; simp only [evalQBFBlocksBool_eq_true_iff, hblk]
    exact hAlign

/-- **Wrathall 1976 `Σ_k^P ≤_m^p QBF_k` Reduction (`sigma_reduces_to_qbfk`):**
every language `L ∈ Σ_k^P` (`k ≥ 1`) polynomial-time many-one reduces to `QBF_k`. -/
theorem sigma_reduces_to_qbfk (k : ℕ) (hk : 1 ≤ k) {L : Lang} (hL : InQuantSigma k L) :
    PolyTimeReducible L (QBFkLang k) := quantLevel_reduces_to_qbfk k hk true hL

/-- **Wrathall 1976 `Π_k^P ≤_m^p co-QBF_k` Reduction (`pi_reduces_to_coQBFk`):**
every language `L ∈ Π_k^P` (`k ≥ 1`) polynomial-time many-one reduces to `co-QBF_k`. -/
theorem pi_reduces_to_coQBFk (k : ℕ) (hk : 1 ≤ k) {L : Lang} (hL : InQuantPi k L) :
    PolyTimeReducible L (coQBFkLang k) := quantLevel_reduces_to_qbfk k hk false hL
/-- **Flagship Theorem 1 (Wrathall 1976, Theorem 4.1 / Proposition 4.2):**
For EVERY level `k ≥ 1`, `QBF_k` is `≤_m^p`-complete for `Σ_k^P` and `co-QBF_k` is
`≤_m^p`-complete for `Π_k^P`. -/
theorem wrathall76_qbfk_complete_for_all_k : ∀ k : ℕ, 1 ≤ k →
      (InQuantSigma k (QBFkLang k) ∧ ∀ L : Lang, InQuantSigma k L → PolyTimeReducible L (QBFkLang k)) ∧
      (InQuantPi k (coQBFkLang k) ∧ ∀ L : Lang, InQuantPi k L → PolyTimeReducible L (coQBFkLang k)) :=
  fun k hk =>
    ⟨⟨qbfk_mem_sigma k hk, fun _ hL => sigma_reduces_to_qbfk k hk hL⟩,
     ⟨coQBFk_mem_pi k hk, fun _ hL => pi_reduces_to_coQBFk k hk hL⟩⟩
/-- **Corollary (Cook-Levin / 3-SAT & 3-DNF-TAUT at `k = 1`):**
At `k = 1`, `QBF_1` (3-CNF satisfiability) is `≤_m^p`-complete for `Σ_1^P = NP`, and
`co-QBF_1` (3-DNF tautology) is `≤_m^p`-complete for `Π_1^P = co-NP`. -/
theorem wrathall76_level1_3sat_and_3dnf_taut_complete :
    (InQuantSigma 1 (QBFkLang 1) ∧ ∀ L : Lang, InQuantSigma 1 L → PolyTimeReducible L (QBFkLang 1)) ∧
    (InQuantPi 1 (coQBFkLang 1) ∧ ∀ L : Lang, InQuantPi 1 L → PolyTimeReducible L (coQBFkLang 1)) :=
  wrathall76_qbfk_complete_for_all_k 1 (Nat.le_refl 1)
end PNP.Wrathall76QBFkCompletenessCore
