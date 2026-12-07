/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import PNP.SM73NonElementaryLowerBoundTheorem
import PNP.SelfReduciblePSPACE
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.ComputablePeanoProof
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Stockmeyer–Meyer 1973 Non-Elementary Word Problems Atlas
This module completes the formalization of L. J. Stockmeyer and A. R. Meyer, *Word problems
requiring exponential time (Preliminary Report)*, 5th ACM STOC, pp. 1–9 (1973),
`doi:10.1145/800125.804029`, and connects it to five complexity and proof-theory modules:
1. **Self-Contained `SM73TM` Diagonalizer & Flagship Theorem 1 (`sm73_sfregex_univ_not_in_dspace_tower`):**
   Compiles `EmitProg` into composable single-tape `TMBlock` machines (`prependBlock_spec`,
   `compileEmitProg_runs`, `diagMachine`) to prove that Star-Free (`{∪, ·, ¬}`) and Extended
   Regular Expression (`{∪, ·, *, ∩, ¬}`) Universality and Equivalence lie outside
   `DSPACE(tower k n)` and `DTIME(tower k n)` for every fixed `k : ℕ`, with infinitely many
   space-violating expressions for every unbounded-tape `SM73TM` decider.
2. **3-Tier Regex Complexity Ladder & Negation-Depth Sharpness:**
   Assembles `sm73_three_tier_regex_complexity_separation` (`FinRegex` `NP`, `PlainRegex`
   `2 ^ (2 * |E|)` subset DFA, `SFRegex` `tower (negDepth + 1) (2 * |E|)` vs. uniform
   `∉ DSPACE(tower k)`) and `sm73_negDepth_zero_vs_unbounded_sharpness`.
3. **Five Cross-Module Bridges & Master Synthesis (`sm73_word_problems_grand_atlas_synthesis`):**
   Bridges `PNP.SelfReduciblePSPACE` (`TQBF` vs. non-elementary regexes),
   `PNP.CKSAPTimeEqPSPACETheorem` (`DSPACE(1) ⊆ PSPACE ∩ APTIME` data complexity for every
   fixed `SFRegex Bool` via `sm73DFAToTapeATM` vs. non-elementary uniform expression complexity),
   `PNP.ComputablePeanoProof` (`PrimrecPred` proof checking in `Peano` vs. decidable
   non-elementary `SFRegex`), `PNP.SATTimeSpaceTradeoff` (`O(T^4)` Cook–Levin vs. succinct
   `Tower(k)`-space regexes), and `PNP.GrandBarrierSynthesis`.
**Prior Art & Honest Scope.** Language-theoretic star-free definitions in `cslib-frontier`
(`Computability/Languages/StarFree.lean`, `WordMSO/StarFree.lean`), Mathlib's
`Computability.RegularExpressions` / `DFA` / `NFA`, Coq `reglang`, and Isabelle AFP establish
algebraic and logical regular-language foundations; here we formalize Stockmeyer–Meyer's 1973
iterated-ruler succinctness, `3-SAT → FinRegex` reduction, and `Tower(k)`-space diagonalization
(distinct from Meyer–Stockmeyer 1972's squaring `{∪, ·, *, ²}` `EXPSPACE`-completeness). Lower
bounds are proved directly over the concrete single-tape `SM73TM` model; unrelativized `P vs NP`
and `P vs PSPACE` remain open.
-/
namespace PNP.WordProblemsStockmeyerMeyer73Atlas
open PNP.SM73ExtendedRegexCore
open PNP.SM73NonElementaryYardstickCore
open PNP.SM73NonElementaryLowerBoundTheorem

/-!
## Section 3B: Type-Indexed `TMBlock` Combinators and `listTape` Semantics
-/
/-- Convert a boolean to its corresponding `SM73TapeSym` bit (`.b0` or `.b1`). -/
def boolToTapeSym (b : Bool) : SM73TapeSym := if b then .b1 else .b0
private theorem boolToTapeSym_bits (b : Bool) : boolToTapeSym b = .b0 ∨ boolToTapeSym b = .b1 := by
  cases b <;> simp [boolToTapeSym]
/-- Finite-prefix tape representation padded with `.blank` at all positions `≥ cells.length`. -/
def listTape (cells : List SM73TapeSym) (pos : ℕ) : SM73TapeSym := cells.getD pos .blank
private theorem initUnbounded_tape_eq_listTape (M : SM73TM) (x : List Bool) :
    (initUnbounded M x).tape = listTape (x.map boolToTapeSym) := by
  ext pos
  simp only [initUnbounded, listTape, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases x[pos]? with
  | none => rfl
  | some b => cases b <;> rfl
private theorem listTape_apply_lt {cells : List SM73TapeSym} {pos : ℕ} (h : pos < cells.length) :
    listTape cells pos = cells[pos] := by
  simp [listTape, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
@[simp] private theorem listTape_apply_length (cells : List SM73TapeSym) : listTape cells cells.length = .blank := by
  simp [listTape, List.getD_eq_getElem?_getD]
private theorem listTape_apply_ge {cells : List SM73TapeSym} {pos : ℕ} (h : cells.length ≤ pos) :
    listTape cells pos = .blank := by
  simp [listTape, List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
private theorem listTape_append_blank (cells : List SM73TapeSym) : listTape (cells ++ [.blank]) = listTape cells := by
  ext pos
  simp only [listTape, List.getD_eq_getElem?_getD]
  rcases lt_trichotomy pos cells.length with hlt | rfl | hgt
  · rw [List.getElem?_append_left hlt]
  · rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_eq_none (le_refl _)]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (le_of_lt hgt)]
private theorem update_listTape_lt {cells : List SM73TapeSym} {pos : ℕ} (h : pos < cells.length) (s : SM73TapeSym) :
    Function.update (listTape cells) pos s = listTape (cells.set pos s) := by
  ext i
  by_cases hi : i = pos
  · subst hi; simp [Function.update, listTape, List.getD_eq_getElem?_getD,
      List.getElem?_set_self h]
  · simp only [Function.update_of_ne hi, listTape, List.getD_eq_getElem?_getD]; rw [List.getElem?_set_ne (Ne.symm hi)]
private theorem update_listTape_length (cells : List SM73TapeSym) (s : SM73TapeSym) :
    Function.update (listTape cells) cells.length s = listTape (cells ++ [s]) := by
  ext i
  by_cases hi : i = cells.length
  · subst hi; simp [Function.update, listTape, List.getD_eq_getElem?_getD]
  · simp only [Function.update_of_ne hi, listTape, List.getD_eq_getElem?_getD]
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · rw [List.getElem?_append_left hlt]
    · let cs := cells ++ [s]
      have h1 : cs[i]? = none := List.getElem?_eq_none (by simp [cs]; omega)
      have h2 : cells[i]? = none := List.getElem?_eq_none (le_of_lt hgt); rw [h1, h2]
@[simp] private theorem update_self_eq (tp : ℕ → SM73TapeSym) (h : ℕ) : Function.update tp h (tp h) = tp := by
  ext i; by_cases hi : i = h <;> simp [Function.update, hi]
/-- Composable finite-state 1-tape `SM73TM` control block (`none` = clean exit). -/
structure TMBlock : Type 1 where
  Q : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  qStart : Q
  step : Q → SM73TapeSym → Option Q × SM73TapeSym × SM73Dir
attribute [instance] TMBlock.fintypeQ TMBlock.decEqQ
/-- Unbounded single step of a `TMBlock` (`none` is sticky). -/
def stepBlock (B : TMBlock) : Option B.Q × ℕ × (ℕ → SM73TapeSym) → Option B.Q × ℕ × (ℕ → SM73TapeSym)
  | (none, h, tp) => (none, h, tp)
  | (some q, h, tp) =>
      let r := B.step q (tp h)
      (r.1, moveHeadNat h r.2.2, Function.update tp h r.2.1)
/-- `t`-step unbounded iteration of `stepBlock B` from `cfg`. -/
def runBlockFrom (B : TMBlock) (cfg : Option B.Q × ℕ × (ℕ → SM73TapeSym)) : ℕ → Option B.Q × ℕ × (ℕ → SM73TapeSym)
  | 0 => cfg
  | t + 1 => stepBlock B (runBlockFrom B cfg t)
private theorem runBlockFrom_add (B : TMBlock) (cfg : Option B.Q × ℕ × (ℕ → SM73TapeSym)) (t₁ t₂ : ℕ) :
    runBlockFrom B cfg (t₁ + t₂) = runBlockFrom B (runBlockFrom B cfg t₁) t₂ := by
  induction t₂ with
  | zero => rfl
  | succ t₂ ih => rw [Nat.add_succ, runBlockFrom, runBlockFrom, ih]
/-- Clean relational spec: `B` started at `(qStart, h₀, tp₀)` exits at `(h₁, tp₁)` in `T ≥ 1` steps while keeping its
  head `< S` throughout. -/
def BlockRunsTo (B : TMBlock) (S h₀ : ℕ) (tp₀ : ℕ → SM73TapeSym) (h₁ : ℕ) (tp₁ : ℕ → SM73TapeSym) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧
    (∀ t < T, (runBlockFrom B (some B.qStart, h₀, tp₀) t).1.isSome = true) ∧
    runBlockFrom B (some B.qStart, h₀, tp₀) T = (none, h₁, tp₁) ∧
    (∀ t ≤ T, (runBlockFrom B (some B.qStart, h₀, tp₀) t).2.1 < S)
/-- Atomic 1-state block applying symbol transformer `w` and moving in direction `d`. -/
def B_step (w : SM73TapeSym → SM73TapeSym) (d : SM73Dir) : TMBlock where
  Q := Unit
  qStart := ()
  step := fun _ g => (none, w g, d)
private theorem BlockRunsTo.step (w : SM73TapeSym → SM73TapeSym) (d : SM73Dir)
    {S h₀ : ℕ} (tp₀ : ℕ → SM73TapeSym) (hh₀ : h₀ < S) (hh₁ : moveHeadNat h₀ d < S) :
    BlockRunsTo (B_step w d) S h₀ tp₀ (moveHeadNat h₀ d) (Function.update tp₀ h₀ (w (tp₀ h₀))) := by
  refine ⟨1, le_refl 1, fun t ht => ?_, rfl, fun t ht => ?_⟩
  · obtain rfl : t = 0 := by omega
    rfl
  · rcases Nat.eq_zero_or_pos t with rfl | _
    · exact hh₀
    · obtain rfl : t = 1 := by omega
      exact hh₁
private def B_nop : TMBlock := B_step id .stay
private def B_writeMove (s : SM73TapeSym) (d : SM73Dir) : TMBlock := B_step (fun _ => s) d
private theorem BlockRunsTo.nop {S h₀ : ℕ} (tp₀ : ℕ → SM73TapeSym) (hh₀ : h₀ < S) :
    BlockRunsTo B_nop S h₀ tp₀ h₀ tp₀ := by
  simpa [B_nop, moveHeadNat] using BlockRunsTo.step id .stay tp₀ hh₀ hh₀
private theorem BlockRunsTo.writeMove (s : SM73TapeSym) (d : SM73Dir) {S h₀ : ℕ}
    (tp₀ : ℕ → SM73TapeSym) (hh₀ : h₀ < S) (hh₁ : moveHeadNat h₀ d < S) :
    BlockRunsTo (B_writeMove s d) S h₀ tp₀ (moveHeadNat h₀ d) (Function.update tp₀ h₀ s) :=
  BlockRunsTo.step (fun _ => s) d tp₀ hh₀ hh₁
/-- Sequential composition `B₁ ;; B₂` over `B₁.Q ⊕ B₂.Q`. -/
def TMBlock.seq (B₁ B₂ : TMBlock) : TMBlock where
  Q := B₁.Q ⊕ B₂.Q
  qStart := Sum.inl B₁.qStart
  step := fun q g =>
    match q with
    | Sum.inl q₁ =>
        let r := B₁.step q₁ g
        (match r.1 with | some q₁' => some (Sum.inl q₁') | none => some (Sum.inr B₂.qStart),
          r.2.1, r.2.2)
    | Sum.inr q₂ =>
        let r := B₂.step q₂ g
        (r.1.map Sum.inr, r.2.1, r.2.2)
infixr:60 " ;; " => TMBlock.seq
private theorem BlockRunsTo.seq {B₁ B₂ : TMBlock} {S h₀ h₁ h₂ : ℕ} {tp₀ tp₁ tp₂ : ℕ → SM73TapeSym}
    (h1 : BlockRunsTo B₁ S h₀ tp₀ h₁ tp₁) (h2 : BlockRunsTo B₂ S h₁ tp₁ h₂ tp₂) :
    BlockRunsTo (B₁ ;; B₂) S h₀ tp₀ h₂ tp₂ := by
  obtain ⟨T₁, hT₁, hact₁, hexit₁, hsp₁⟩ := h1; obtain ⟨T₂, hT₂, hact₂, hexit₂, hsp₂⟩ := h2
  let init₁ := (some B₁.qStart, h₀, tp₀); let initS := (some (B₁ ;; B₂).qStart, h₀, tp₀)
  have hL : ∀ t < T₁, ∃ q : B₁.Q,
      runBlockFrom B₁ init₁ t = (some q, (runBlockFrom B₁ init₁ t).2) ∧
      runBlockFrom (B₁ ;; B₂) initS t = (some (Sum.inl q), (runBlockFrom B₁ init₁ t).2) := by
    intro t ht
    induction t with
    | zero => exact ⟨B₁.qStart, rfl, rfl⟩
    | succ t ih =>
      obtain ⟨q, hq1, hqS⟩ := ih (Nat.lt_of_succ_lt ht); have hsome := hact₁ (t + 1) ht
      rw [runBlockFrom, hq1, stepBlock] at hsome ⊢
      cases hr : (B₁.step q ((runBlockFrom B₁ init₁ t).2.2 (runBlockFrom B₁ init₁ t).2.1)).1 with
      | none => simp [hr] at hsome
      | some q' => exact ⟨q', rfl, by rw [runBlockFrom, hqS]; simp [stepBlock, TMBlock.seq, hr]⟩
  let s1 : Option (B₁ ;; B₂).Q × ℕ × (ℕ → SM73TapeSym) := (some (Sum.inr B₂.qStart), h₁, tp₁)
  have hmid : runBlockFrom (B₁ ;; B₂) initS T₁ = s1 := by
    obtain ⟨t', rfl⟩ : ∃ t', T₁ = t' + 1 := ⟨T₁ - 1, by omega⟩
    obtain ⟨q, hq1, hqS⟩ := hL t' (Nat.lt_succ_self t'); rw [runBlockFrom, hq1, stepBlock] at hexit₁
    rw [runBlockFrom, hqS]
    cases hr : (B₁.step q ((runBlockFrom B₁ init₁ t').2.2 (runBlockFrom B₁ init₁ t').2.1)).1 with
    | some _ => rw [hr] at hexit₁; simp at hexit₁
    | none =>
      rw [hr] at hexit₁
      injection hexit₁ with _ hrest
      injection hrest with hh1 htp1
      simp [stepBlock, TMBlock.seq, hr, hh1, htp1, s1]
  let init₂ := (some B₂.qStart, h₁, tp₁)
  have hR : ∀ u ≤ T₂, runBlockFrom (B₁ ;; B₂) s1 u =
      ((runBlockFrom B₂ init₂ u).1.map (fun q => (Sum.inr q : (B₁ ;; B₂).Q)),
        (runBlockFrom B₂ init₂ u).2) := by
    intro u hu
    induction u with
    | zero => rfl
    | succ u ih =>
      have hu_lt : u < T₂ := Nat.lt_of_succ_le hu; have hsome := hact₂ u hu_lt
      cases hru : runBlockFrom B₂ init₂ u with
      | mk o rest =>
        cases o with
        | none => rw [hru] at hsome; simp at hsome
        | some q =>
          rw [runBlockFrom, ih (le_of_lt hu_lt), hru, runBlockFrom, hru]; rfl
  refine ⟨T₁ + T₂, by omega, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · by_cases hlt : t < T₁
    · obtain ⟨q, _, hqS⟩ := hL t hlt; rw [hqS]; rfl
    · rw [show t = T₁ + (t - T₁) by omega, runBlockFrom_add, hmid, hR (t - T₁) (by omega)]
      have ho := hact₂ (t - T₁) (by omega)
      cases hopt : (runBlockFrom B₂ init₂ (t - T₁)).1 with
      | none => rw [hopt] at ho; exact nomatch ho
      | some _ => rfl
  · rw [runBlockFrom_add, hmid, hR T₂ (le_refl _), hexit₂]; rfl
  · by_cases hlt : t < T₁
    · obtain ⟨q, _, hqS⟩ := hL t hlt; rw [hqS]; exact hsp₁ t (le_of_lt hlt)
    · rw [show t = T₁ + (t - T₁) by omega, runBlockFrom_add, hmid, hR (t - T₁) (by omega)]
      exact hsp₂ (t - T₁) (by omega)
/-- Structured `while` loop block over `Option body.Q`. -/
def B_while (cond : SM73TapeSym → Bool) (body : TMBlock) : TMBlock where
  Q := Option body.Q
  qStart := none
  step := fun q g =>
    match q with
    | none => if cond g then (some (some body.qStart), g, .stay) else (none, g, .stay)
    | some qb =>
        let r := body.step qb g
        (match r.1 with | some qb' => some (some qb') | none => some none, r.2.1, r.2.2)
private theorem BlockRunsTo.while_false {cond : SM73TapeSym → Bool} (body : TMBlock)
    {S h₀ : ℕ} {tp₀ : ℕ → SM73TapeSym} (hc : cond (tp₀ h₀) = false) (hh₀ : h₀ < S) :
    BlockRunsTo (B_while cond body) S h₀ tp₀ h₀ tp₀ := by
  refine ⟨1, le_refl 1, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · obtain rfl : t = 0 := by omega
    rfl
  · simp [runBlockFrom, stepBlock, B_while, hc, moveHeadNat]
  · rcases Nat.eq_zero_or_pos t with rfl | _
    · exact hh₀
    · obtain rfl : t = 1 := by omega
      simp [runBlockFrom, stepBlock, B_while, hc, moveHeadNat, hh₀]
private theorem BlockRunsTo.while_true {cond : SM73TapeSym → Bool} {body : TMBlock}
    {S h₀ h₁ h₂ : ℕ} {tp₀ tp₁ tp₂ : ℕ → SM73TapeSym}
    (hc : cond (tp₀ h₀) = true)
    (hb : BlockRunsTo body S h₀ tp₀ h₁ tp₁)
    (hw : BlockRunsTo (B_while cond body) S h₁ tp₁ h₂ tp₂) :
    BlockRunsTo (B_while cond body) S h₀ tp₀ h₂ tp₂ := by
  obtain ⟨Tb, hTb, hactb, hexitb, hspb⟩ := hb; obtain ⟨Tw, hTw, hactw, hexitw, hspw⟩ := hw; let W := B_while cond body
  let initW := (some W.qStart, h₀, tp₀); let initB := (some body.qStart, h₀, tp₀)
  let s1 : Option W.Q × ℕ × (ℕ → SM73TapeSym) := (some (some body.qStart), h₀, tp₀)
  have h1 : runBlockFrom W initW 1 = s1 := by
    simp [runBlockFrom, stepBlock, W, B_while, hc, moveHeadNat, initW, s1]
  have hbody : ∀ u < Tb, ∃ q : body.Q,
      runBlockFrom body initB u = (some q, (runBlockFrom body initB u).2) ∧
      runBlockFrom W s1 u = (some (some q), (runBlockFrom body initB u).2) := by
    intro u hu
    induction u with
    | zero => exact ⟨body.qStart, rfl, rfl⟩
    | succ u ih =>
      obtain ⟨q, hqB, hqW⟩ := ih (Nat.lt_of_succ_lt hu); have hsome := hactb (u + 1) hu
      rw [runBlockFrom, hqB, stepBlock] at hsome ⊢
      cases hr : (body.step q ((runBlockFrom body initB u).2.2 (runBlockFrom body initB u).2.1)).1 with
      | none => simp [hr] at hsome
      | some q' => exact ⟨q', rfl, by rw [runBlockFrom, hqW]; simp [stepBlock, W, B_while, hr]⟩
  have hback : runBlockFrom W s1 Tb = (some W.qStart, h₁, tp₁) := by
    obtain ⟨u', rfl⟩ : ∃ u', Tb = u' + 1 := ⟨Tb - 1, by omega⟩
    obtain ⟨q, hqB, hqW⟩ := hbody u' (Nat.lt_succ_self u'); rw [runBlockFrom, hqB, stepBlock] at hexitb
    rw [runBlockFrom, hqW]
    cases hr : (body.step q ((runBlockFrom body initB u').2.2 (runBlockFrom body initB u').2.1)).1 with
    | some _ => rw [hr] at hexitb; simp at hexitb
    | none =>
      rw [hr] at hexitb
      injection hexitb with _ hrest
      injection hrest with hh1 htp1
      simp [stepBlock, W, B_while, hr, hh1, htp1]
  have htot : ∀ d, runBlockFrom W initW (1 + Tb + d) =
      runBlockFrom W (some W.qStart, h₁, tp₁) d := fun d => by
    rw [runBlockFrom_add W initW (1 + Tb) d, runBlockFrom_add W initW 1 Tb, h1, hback]
  refine ⟨1 + Tb + Tw, by omega, fun t ht => ?_, by rw [htot Tw, hexitw], fun t ht => ?_⟩
  · by_cases ht0 : t = 0
    · subst ht0; rfl
    · by_cases htb : t < 1 + Tb
      · obtain ⟨q, _, hqW⟩ := hbody (t - 1) (by omega)
        rw [show t = 1 + (t - 1) by omega, runBlockFrom_add, h1, hqW]; rfl
      · rw [show t = 1 + Tb + (t - (1 + Tb)) by omega, htot]
        exact hactw (t - (1 + Tb)) (by omega)
  · by_cases ht0 : t = 0
    · subst ht0; exact hspb 0 (Nat.zero_le _)
    · by_cases htb : t < 1 + Tb
      · obtain ⟨q, _, hqW⟩ := hbody (t - 1) (by omega)
        rw [show t = 1 + (t - 1) by omega, runBlockFrom_add, h1, hqW]
        exact hspb (t - 1) (by omega)
      · rw [show t = 1 + Tb + (t - (1 + Tb)) by omega, htot]
        exact hspw (t - (1 + Tb)) (by omega)
/-- Conditional branch block `B_ifSym sym bThen bElse` over `Option (bThen.Q ⊕ bElse.Q)`. -/
def B_ifSym (sym : SM73TapeSym) (bThen bElse : TMBlock) : TMBlock where
  Q := Option (bThen.Q ⊕ bElse.Q)
  qStart := none
  step := fun q g =>
    match q with
    | none =>
        if g == sym then (some (some (Sum.inl bThen.qStart)), g, .stay)
        else (some (some (Sum.inr bElse.qStart)), g, .stay)
    | some (Sum.inl qt) =>
        let r := bThen.step qt g
        (r.1.map (fun qt' => some (Sum.inl qt')), r.2.1, r.2.2)
    | some (Sum.inr qe) =>
        let r := bElse.step qe g
        (r.1.map (fun qe' => some (Sum.inr qe')), r.2.1, r.2.2)
private theorem BlockRunsTo.ifSym_eq {sym : SM73TapeSym} {bThen bElse : TMBlock}
    {S h₀ h₁ : ℕ} {tp₀ tp₁ : ℕ → SM73TapeSym}
    (hs : tp₀ h₀ = sym) (ht : BlockRunsTo bThen S h₀ tp₀ h₁ tp₁) :
    BlockRunsTo (B_ifSym sym bThen bElse) S h₀ tp₀ h₁ tp₁ := by
  obtain ⟨T, hT, hact, hexit, hsp⟩ := ht; let B := B_ifSym sym bThen bElse; let initB := (some B.qStart, h₀, tp₀)
  let initT := (some bThen.qStart, h₀, tp₀)
  let s1 : Option B.Q × ℕ × (ℕ → SM73TapeSym) := (some (some (Sum.inl bThen.qStart)), h₀, tp₀)
  have h1 : runBlockFrom B initB 1 = s1 := by
    simp [runBlockFrom, stepBlock, B, B_ifSym, hs, moveHeadNat, initB, s1]
  have hsim : ∀ u ≤ T, runBlockFrom B s1 u =
      ((runBlockFrom bThen initT u).1.map (fun q => (some (Sum.inl q) : B.Q)),
        (runBlockFrom bThen initT u).2) := by
    intro u hu
    induction u with
    | zero => rfl
    | succ u ih =>
      have hu_lt : u < T := Nat.lt_of_succ_le hu; have hsome := hact u hu_lt
      cases hru : runBlockFrom bThen initT u with
      | mk o rest =>
        cases o with
        | none => rw [hru] at hsome; simp at hsome
        | some q =>
          rw [runBlockFrom, ih (le_of_lt hu_lt), hru, runBlockFrom, hru]; rfl
  refine ⟨1 + T, by omega, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | _
    · rfl
    · rw [show t = 1 + (t - 1) by omega, runBlockFrom_add, h1, hsim (t - 1) (by omega)]
      have ho := hact (t - 1) (by omega)
      cases hopt : (runBlockFrom bThen initT (t - 1)).1 with
      | none => rw [hopt] at ho; exact nomatch ho
      | some _ => rfl
  · rw [runBlockFrom_add, h1, hsim T (le_refl _), hexit]; rfl
  · rcases Nat.eq_zero_or_pos t with rfl | _
    · exact hsp 0 (Nat.zero_le _)
    · rw [show t = 1 + (t - 1) by omega, runBlockFrom_add, h1, hsim (t - 1) (by omega)]
      exact hsp (t - 1) (by omega)
private theorem BlockRunsTo.ifSym_ne {sym : SM73TapeSym} {bThen bElse : TMBlock}
    {S h₀ h₁ : ℕ} {tp₀ tp₁ : ℕ → SM73TapeSym}
    (hs : tp₀ h₀ ≠ sym) (he : BlockRunsTo bElse S h₀ tp₀ h₁ tp₁) :
    BlockRunsTo (B_ifSym sym bThen bElse) S h₀ tp₀ h₁ tp₁ := by
  obtain ⟨T, hT, hact, hexit, hsp⟩ := he; let B := B_ifSym sym bThen bElse; let initB := (some B.qStart, h₀, tp₀)
  let initE := (some bElse.qStart, h₀, tp₀)
  let s1 : Option B.Q × ℕ × (ℕ → SM73TapeSym) := (some (some (Sum.inr bElse.qStart)), h₀, tp₀)
  have hbeq : (tp₀ h₀ == sym) = false := beq_false_of_ne hs
  have h1 : runBlockFrom B initB 1 = s1 := by
    simp [runBlockFrom, stepBlock, B, B_ifSym, hbeq, moveHeadNat, initB, s1]
  have hsim : ∀ u ≤ T, runBlockFrom B s1 u =
      ((runBlockFrom bElse initE u).1.map (fun q => (some (Sum.inr q) : B.Q)),
        (runBlockFrom bElse initE u).2) := by
    intro u hu
    induction u with
    | zero => rfl
    | succ u ih =>
      have hu_lt : u < T := Nat.lt_of_succ_le hu; have hsome := hact u hu_lt
      cases hru : runBlockFrom bElse initE u with
      | mk o rest =>
        cases o with
        | none => rw [hru] at hsome; simp at hsome
        | some q =>
          rw [runBlockFrom, ih (le_of_lt hu_lt), hru, runBlockFrom, hru]; rfl
  refine ⟨1 + T, by omega, fun t ht => ?_, ?_, fun t ht => ?_⟩
  · rcases Nat.eq_zero_or_pos t with rfl | _
    · rfl
    · rw [show t = 1 + (t - 1) by omega, runBlockFrom_add, h1, hsim (t - 1) (by omega)]
      have ho := hact (t - 1) (by omega)
      cases hopt : (runBlockFrom bElse initE (t - 1)).1 with
      | none => rw [hopt] at ho; exact nomatch ho
      | some _ => rfl
  · rw [runBlockFrom_add, h1, hsim T (le_refl _), hexit]; rfl
  · rcases Nat.eq_zero_or_pos t with rfl | _
    · exact hsp 0 (Nat.zero_le _)
    · rw [show t = 1 + (t - 1) by omega, runBlockFrom_add, h1, hsim (t - 1) (by omega)]
      exact hsp (t - 1) (by omega)
/-- 3-way dispatch block for `{.b0, .b1, .mSep}` cells inside `left`. -/
def B_branchLeft3 (f : SM73TapeSym → TMBlock) : TMBlock := B_ifSym .b0 (f .b0) (B_ifSym .b1 (f .b1) (f .mSep))
private theorem BlockRunsTo.branchLeft3 (f : SM73TapeSym → TMBlock) {S h₀ h₁ : ℕ} {tp₀ tp₁ : ℕ → SM73TapeSym}
    (hvalid : tp₀ h₀ = .b0 ∨ tp₀ h₀ = .b1 ∨ tp₀ h₀ = .mSep)
    (hf : BlockRunsTo (f (tp₀ h₀)) S h₀ tp₀ h₁ tp₁) :
    BlockRunsTo (B_branchLeft3 f) S h₀ tp₀ h₁ tp₁ := by
  rcases hvalid with h0 | h1 | hm
  · exact BlockRunsTo.ifSym_eq h0 (h0 ▸ hf)
  · exact BlockRunsTo.ifSym_ne (by rw [h1]; decide) (BlockRunsTo.ifSym_eq h1 (h1 ▸ hf))
  · exact BlockRunsTo.ifSym_ne (by rw [hm]; decide)
      (BlockRunsTo.ifSym_ne (by rw [hm]; decide) (hm ▸ hf))
/-- Prepend a preprocessing `TMBlock` onto an `SM73TM` `D` via `Fintype.equivFin`. -/
noncomputable def prependBlock (prep : TMBlock) (D : SM73TM) : SM73TM :=
  let e := Fintype.equivFin (prep.Q ⊕ Fin D.numStates)
  { numStates := Fintype.card (prep.Q ⊕ Fin D.numStates)
    numStates_pos := by
      rw [Fintype.card_sum]; exact Nat.add_pos_left (Fintype.card_pos_iff.mpr ⟨prep.qStart⟩) _
    qStart := e (Sum.inl prep.qStart)
    qAccept := e (Sum.inr D.qAccept)
    step := fun q g =>
      match e.symm q with
      | Sum.inl qp =>
          let r := prep.step qp g
          (match r.1 with | some qp' => e (Sum.inl qp') | none => e (Sum.inr D.qStart),
            r.2.1, r.2.2)
      | Sum.inr qd =>
          let r := D.step qd g
          (e (Sum.inr r.1), r.2.1, r.2.2) }
private theorem prependBlock_step_inl (prep : TMBlock) (D : SM73TM) (qp : prep.Q) (g : SM73TapeSym) :
    let e := Fintype.equivFin (prep.Q ⊕ Fin D.numStates)
    (prependBlock prep D).step (e (Sum.inl qp)) g =
      let r := prep.step qp g
      (match r.1 with | some qp' => e (Sum.inl qp') | none => e (Sum.inr D.qStart),
        r.2.1, r.2.2) := by
  simp [prependBlock]
private theorem prependBlock_step_inr (prep : TMBlock) (D : SM73TM) (qd : Fin D.numStates) (g : SM73TapeSym) :
    let e := Fintype.equivFin (prep.Q ⊕ Fin D.numStates)
    (prependBlock prep D).step (e (Sum.inr qd)) g =
      let r := D.step qd g
      (e (Sum.inr r.1), r.2.1, r.2.2) := by
  simp [prependBlock]
private theorem prependBlock_spec (prep : TMBlock) (D : SM73TM) (x y : List Bool) (S : ℕ)
    (hprep : BlockRunsTo prep S 0 (initUnbounded (prependBlock prep D) x).tape
      0 (initUnbounded D y).tape)
    (hDsp : ∀ u : ℕ, (runUnbounded D y u).head < S) :
    (∀ t : ℕ, (runUnbounded (prependBlock prep D) x t).head < S) ∧
    ((∃ t : ℕ, (runUnbounded (prependBlock prep D) x t).state = (prependBlock prep D).qAccept) ↔
      (∃ u : ℕ, (runUnbounded D y u).state = D.qAccept)) := by
  let M := prependBlock prep D; let e := Fintype.equivFin (prep.Q ⊕ Fin D.numStates)
  obtain ⟨T, hT, hact, hexit, hsp⟩ := hprep; let initP := (some prep.qStart, 0, (initUnbounded M x).tape)
  have hpre : ∀ t < T, ∃ q : prep.Q,
      runBlockFrom prep initP t = (some q, (runUnbounded M x t).head, (runUnbounded M x t).tape) ∧
      (runUnbounded M x t).state = e (Sum.inl q) := by
    intro t ht
    induction t with
    | zero => exact ⟨prep.qStart, rfl, rfl⟩
    | succ t ih =>
      obtain ⟨q, hqP, hqM⟩ := ih (Nat.lt_of_succ_lt ht); have hsome := hact (t + 1) ht
      rw [runBlockFrom, hqP, stepBlock] at hsome ⊢
      have hne_acc : (runUnbounded M x t).state ≠ M.qAccept := by
        rw [hqM]; intro he; exact Sum.inl_ne_inr (e.injective he)
      have hst : M.step (runUnbounded M x t).state ((runUnbounded M x t).tape (runUnbounded M x t).head) =
          let r := prep.step q ((runUnbounded M x t).tape (runUnbounded M x t).head)
          (match r.1 with | some qp' => e (Sum.inl qp') | none => e (Sum.inr D.qStart),
            r.2.1, r.2.2) := by
        rw [hqM]; exact prependBlock_step_inl prep D q _
      cases hr : (prep.step q ((runUnbounded M x t).tape (runUnbounded M x t).head)).1 with
      | none => simp [hr] at hsome
      | some q' =>
        refine ⟨q', ?_, ?_⟩
        · simp only [runUnbounded, stepUnbounded, hne_acc, ↓reduceIte, hst, hr]
        · simp only [runUnbounded, stepUnbounded, hne_acc, ↓reduceIte, hst, hr]; rfl
  have hmid : runUnbounded M x T = ⟨e (Sum.inr D.qStart), 0, (initUnbounded D y).tape⟩ := by
    obtain ⟨t', rfl⟩ : ∃ t', T = t' + 1 := ⟨T - 1, by omega⟩
    obtain ⟨q, hqP, hqM⟩ := hpre t' (Nat.lt_succ_self t'); rw [runBlockFrom, hqP, stepBlock] at hexit
    have hne_acc : (runUnbounded M x t').state ≠ M.qAccept := by
      rw [hqM]; intro he; exact Sum.inl_ne_inr (e.injective he)
    have hst : M.step (runUnbounded M x t').state ((runUnbounded M x t').tape (runUnbounded M x t').head) =
        let r := prep.step q ((runUnbounded M x t').tape (runUnbounded M x t').head)
        (match r.1 with | some qp' => e (Sum.inl qp') | none => e (Sum.inr D.qStart),
          r.2.1, r.2.2) := by
      rw [hqM]; exact prependBlock_step_inl prep D q _
    cases hr : (prep.step q ((runUnbounded M x t').tape (runUnbounded M x t').head)).1 with
    | some _ => rw [hr] at hexit; simp at hexit
    | none =>
      rw [hr] at hexit
      injection hexit with _ hrest
      injection hrest with hh1 htp1
      simp only [runUnbounded, stepUnbounded, hne_acc, ↓reduceIte, hst, hr, hh1, htp1]
  have hpost : ∀ u : ℕ, runUnbounded (prependBlock prep D) x (T + u) =
      ⟨e (Sum.inr (runUnbounded D y u).state),
        (runUnbounded D y u).head, (runUnbounded D y u).tape⟩ := by
    intro u
    induction u with
    | zero => exact hmid
    | succ u ih =>
      rw [Nat.add_succ, runUnbounded, ih, runUnbounded]
      by_cases hacc : (runUnbounded D y u).state = D.qAccept
      · have haccM : (e (Sum.inr (runUnbounded D y u).state) : Fin (prependBlock prep D).numStates) =
            (prependBlock prep D).qAccept := by
          rw [hacc]; rfl
        simp only [stepUnbounded, hacc, ↓reduceIte]
        split
        · rfl
        · rename_i hne; exact absurd haccM hne
      · have hneM : (e (Sum.inr (runUnbounded D y u).state) : Fin (prependBlock prep D).numStates) ≠
            (prependBlock prep D).qAccept := fun he =>
          hacc (Sum.inr.inj (e.injective he))
        have hst := prependBlock_step_inr prep D (runUnbounded D y u).state
          ((runUnbounded D y u).tape (runUnbounded D y u).head)
        simp only [stepUnbounded, hacc, ↓reduceIte]
        split
        · rename_i heq; exact absurd heq hneM
        · change ({ state := ((prependBlock prep D).step (e (Sum.inr (runUnbounded D y u).state)) _).1,
                    head := moveHeadNat _ ((prependBlock prep D).step (e (Sum.inr (runUnbounded D y u).state)) _).2.2,
                    tape := Function.update _ _ ((prependBlock prep D).step (e (Sum.inr (runUnbounded D y u).state))
                      _).2.1 } :
                  UnboundedConfig (prependBlock prep D)) = _
          rw [hst]
  refine ⟨fun t => ?_, ?_⟩
  · by_cases hlt : t < T
    · obtain ⟨q, hqP, _⟩ := hpre t hlt; have hs := hsp t (le_of_lt hlt); rw [hqP] at hs; exact hs
    · rw [show t = T + (t - T) by omega, hpost]
      exact hDsp (t - T)
  · constructor
    · rintro ⟨t, ht⟩
      by_cases hlt : t < T
      · obtain ⟨q, _, hqM⟩ := hpre t hlt; rw [hqM] at ht; exact absurd (e.injective ht) Sum.inl_ne_inr
      · rw [show t = T + (t - T) by omega, hpost] at ht
        exact ⟨t - T, Sum.inr.inj (e.injective ht)⟩
    · rintro ⟨u, hu⟩
      exact ⟨T + u, by rw [hpost, hu]; rfl⟩

/-! ### Movement and Emitter Primitives on `listTape` -/
private def B_moveWhile (cond : SM73TapeSym → Bool) (d : SM73Dir) : TMBlock := B_while cond (B_step id d)
private theorem moveWhile_right_to_stop {cond : SM73TapeSym → Bool} {S : ℕ}
    (pre mid : List SM73TapeSym) (stop : SM73TapeSym) (suf : List SM73TapeSym)
    (hstop : cond stop = false) (hmid : ∀ a ∈ mid, cond a = true)
    (hsp : pre.length + mid.length < S) :
    BlockRunsTo (B_moveWhile cond .right) S pre.length
      (listTape (pre ++ mid ++ [stop] ++ suf))
      (pre.length + mid.length) (listTape (pre ++ mid ++ [stop] ++ suf)) := by
  induction mid generalizing pre with
  | nil =>
      have hcell : listTape (pre ++ [] ++ [stop] ++ suf) pre.length = stop := by
        rw [listTape_apply_lt (by simp)]; simp
      exact BlockRunsTo.while_false _ (by rw [hcell]; exact hstop) (by omega)
  | cons a mid ih =>
      let cells := pre ++ (a :: mid) ++ [stop] ++ suf
      have hcell : listTape cells pre.length = a := by
        rw [listTape_apply_lt (by simp [cells])]; simp [cells]
      have hc : cond (listTape cells pre.length) = true := by
        rw [hcell]; exact hmid a List.mem_cons_self
      have hstep : BlockRunsTo (B_step id .right) S pre.length (listTape cells)
          (pre.length + 1) (listTape cells) := by
        simpa [moveHeadNat] using BlockRunsTo.step id .right (listTape cells) (by omega)
          (by simp [moveHeadNat]; simp at hsp; omega)
      have heq_c : cells = (pre ++ [a]) ++ mid ++ [stop] ++ suf := by simp [cells, List.append_assoc]
      have hih := ih (pre ++ [a]) (fun b hb => hmid b (List.mem_cons_of_mem _ hb))
        (by simp at hsp ⊢; omega)
      rw [← heq_c, List.length_append, List.length_singleton, Nat.add_assoc,
        Nat.add_comm 1 mid.length] at hih
      exact BlockRunsTo.while_true hc hstep hih
private theorem moveWhile_right_to_blank {cond : SM73TapeSym → Bool} {S : ℕ} (pre mid : List SM73TapeSym)
    (hblank : cond .blank = false) (hmid : ∀ a ∈ mid, cond a = true)
    (hsp : (pre ++ mid).length < S) :
    BlockRunsTo (B_moveWhile cond .right) S pre.length
      (listTape (pre ++ mid)) (pre ++ mid).length (listTape (pre ++ mid)) := by
  induction mid generalizing pre with
  | nil =>
      simp only [List.append_nil] at hsp ⊢
      exact BlockRunsTo.while_false _ (by rw [listTape_apply_length]; exact hblank) hsp
  | cons a mid ih =>
      let cells := pre ++ (a :: mid)
      have hcell : listTape cells pre.length = a := by
        rw [listTape_apply_lt (by simp [cells])]; simp [cells]
      have hc : cond (listTape cells pre.length) = true := by
        rw [hcell]; exact hmid a List.mem_cons_self
      have hstep : BlockRunsTo (B_step id .right) S pre.length (listTape cells)
          (pre.length + 1) (listTape cells) := by
        simpa [moveHeadNat] using BlockRunsTo.step id .right (listTape cells)
          (by simp at hsp; omega) (by simp [moveHeadNat]; simp at hsp; omega)
      have heq_c : cells = (pre ++ [a]) ++ mid := by simp [cells, List.append_assoc]
      have hih := ih (pre ++ [a]) (fun b hb => hmid b (List.mem_cons_of_mem _ hb))
        (by simpa [List.append_assoc] using hsp)
      rw [← heq_c, List.length_append, List.length_singleton] at hih; exact BlockRunsTo.while_true hc hstep hih
private theorem moveWhile_left_to_stop {cond : SM73TapeSym → Bool} {S : ℕ}
    (pre : List SM73TapeSym) (stop : SM73TapeSym) (mid suf : List SM73TapeSym)
    (hstop : cond stop = false) (hmid : ∀ a ∈ mid, cond a = true)
    (hsp : pre.length + mid.length < S) :
    BlockRunsTo (B_moveWhile cond .left) S (pre.length + mid.length)
      (listTape (pre ++ [stop] ++ mid ++ suf))
      pre.length (listTape (pre ++ [stop] ++ mid ++ suf)) := by
  induction mid using List.reverseRecOn generalizing suf with
  | nil =>
      have hcell : listTape (pre ++ [stop] ++ [] ++ suf) pre.length = stop := by
        rw [listTape_apply_lt (by simp)]; simp
      have hcf : cond (listTape (pre ++ [stop] ++ [] ++ suf) pre.length) = false := by
        rw [hcell]; exact hstop
      exact BlockRunsTo.while_false _ hcf (by simpa using hsp)
  | append_singleton mid a ih =>
      let cells := pre ++ [stop] ++ (mid ++ [a]) ++ suf
      have hpos : pre.length + (mid ++ [a]).length = pre.length + mid.length + 1 := by simp; omega
      have hcell : listTape cells (pre.length + mid.length + 1) = a := by
        have hsplit : cells = (pre ++ [stop] ++ mid) ++ (a :: suf) := by
          simp [cells, List.append_assoc]
        have hlen_p : (pre ++ [stop] ++ mid).length = pre.length + mid.length + 1 := by simp; omega
        simp [listTape, List.getD_eq_getElem?_getD, hsplit, ← hlen_p]
      have hc : cond (listTape cells (pre.length + mid.length + 1)) = true := by
        rw [hcell]; exact hmid a (by simp)
      have hstep : BlockRunsTo (B_step id .left) S (pre.length + mid.length + 1) (listTape cells)
          (pre.length + mid.length) (listTape cells) := by
        have hs0 := BlockRunsTo.step id .left (listTape cells)
          (h₀ := pre.length + mid.length + 1) (S := S)
          (by simp at hsp; omega) (by simp [moveHeadNat]; simp at hsp; omega)
        simpa [moveHeadNat] using hs0
      have heq_c : cells = pre ++ [stop] ++ mid ++ (a :: suf) := by simp [cells, List.append_assoc]
      have hih := ih (a :: suf) (fun b hb => hmid b (by simp [hb])) (by simp at hsp; omega); rw [← heq_c] at hih
      rw [hpos]; exact BlockRunsTo.while_true hc hstep hih

/-!
## Section 3C: Emitter Gadgets, `compileEmitProg`, and Flagship Theorem 1
-/
instance : Fintype SM73TapeSym where
  elems := ⟨SM73TapeSym.all, by decide⟩
  complete := fun x => x.mem_all
private theorem BlockRunsTo.moveId (S : ℕ) (d : SM73Dir) (tp : ℕ → SM73TapeSym) (h₀ h₁ : ℕ)
    (hm : moveHeadNat h₀ d = h₁) (hh₀ : h₀ < S) (hh₁ : h₁ < S) :
    BlockRunsTo (B_step id d) S h₀ tp h₁ tp := by
  have hs := BlockRunsTo.step (S := S) (h₀ := h₀) id d tp hh₀ (hm ▸ hh₁); dsimp only [id] at hs
  rw [hm, update_self_eq] at hs; exact hs
private def emitCells (left : List SM73TapeSym) (out : List Bool) : List SM73TapeSym :=
  [SM73TapeSym.wall] ++ left ++ [SM73TapeSym.wall] ++ out.map boolToTapeSym
private def ValidLeft (left : List SM73TapeSym) : Prop := ∀ a ∈ left, a = .b0 ∨ a = .b1 ∨ a = .mSep
private theorem validLeft_not_special {left : List SM73TapeSym} (h : ValidLeft left)
    {a : SM73TapeSym} (ha : a ∈ left) :
    a ≠ .wall ∧ a ≠ .blank ∧ a ≠ .sep ∧ a ≠ .m0 := by
  rcases h a ha with rfl | rfl | rfl <;> decide
private theorem map_boolToTapeSym_validLeft (bs : List Bool) : ValidLeft (bs.map boolToTapeSym) := by
  intro a ha; rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
  cases b <;> simp [boolToTapeSym]
private theorem map_boolToTapeSym_not_special (bs : List Bool) {a : SM73TapeSym} (ha : a ∈ bs.map boolToTapeSym) :
    a ≠ .wall ∧ a ≠ .blank ∧ a ≠ .sep ∧ a ≠ .m0 :=
  validLeft_not_special (map_boolToTapeSym_validLeft bs) ha
private theorem set_sandwich (pre : List SM73TapeSym) (old new : SM73TapeSym) (suf : List SM73TapeSym) :
    (pre ++ [old] ++ suf).set pre.length new = pre ++ [new] ++ suf := by
  induction pre with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, List.length_cons, List.set_cons_succ]; rw [ih]
private theorem listTape_get_sandwich (pre : List SM73TapeSym) (c : SM73TapeSym) (suf : List SM73TapeSym) :
    listTape (pre ++ [c] ++ suf) pre.length = c := by
  simp [listTape, List.getD_eq_getElem?_getD, List.append_assoc]
private theorem emitCells_get_mid (midL : List SM73TapeSym) (c : SM73TapeSym)
    (midR : List SM73TapeSym) (out : List Bool) :
    listTape (emitCells (midL ++ [c] ++ midR) out) (1 + midL.length) = c := by
  have heq : emitCells (midL ++ [c] ++ midR) out =
      ([SM73TapeSym.wall] ++ midL) ++ [c] ++ (midR ++ [SM73TapeSym.wall] ++ out.map boolToTapeSym) := by
    simp [emitCells, List.append_assoc]
  have hlen : ([SM73TapeSym.wall] ++ midL).length = 1 + midL.length := by simp; omega
  rw [heq, ← hlen, listTape_get_sandwich]
private theorem emitCells_write_mid (S : ℕ) (midL : List SM73TapeSym) (old new : SM73TapeSym)
    (midR : List SM73TapeSym) (out : List Bool) (d : SM73Dir) (h₁ : ℕ)
    (hm : moveHeadNat (1 + midL.length) d = h₁)
    (hsp : (emitCells (midL ++ [old] ++ midR) out).length < S) :
    BlockRunsTo (B_writeMove new d) S (1 + midL.length)
      (listTape (emitCells (midL ++ [old] ++ midR) out))
      h₁ (listTape (emitCells (midL ++ [new] ++ midR) out)) := by
  have hh0 : 1 + midL.length < S := by simp [emitCells] at hsp; omega
  have hh1 : h₁ < S := by subst hm; cases d <;> simp [moveHeadNat] <;> (simp [emitCells] at hsp; omega)
  have hs := BlockRunsTo.writeMove (S := S) (h₀ := 1 + midL.length) new d
    (listTape (emitCells (midL ++ [old] ++ midR) out)) hh0 (hm ▸ hh1)
  have htp : Function.update (listTape (emitCells (midL ++ [old] ++ midR) out))
      (1 + midL.length) new = listTape (emitCells (midL ++ [new] ++ midR) out) := by
    have heq1 : emitCells (midL ++ [old] ++ midR) out =
        ([SM73TapeSym.wall] ++ midL) ++ [old] ++ (midR ++ [SM73TapeSym.wall] ++ out.map boolToTapeSym) := by
      simp [emitCells, List.append_assoc]
    have heq2 : emitCells (midL ++ [new] ++ midR) out =
        ([SM73TapeSym.wall] ++ midL) ++ [new] ++ (midR ++ [SM73TapeSym.wall] ++ out.map boolToTapeSym) := by
      simp [emitCells, List.append_assoc]
    have hlen : 1 + midL.length = ([SM73TapeSym.wall] ++ midL).length := by simp; omega
    rw [heq1, heq2, hlen, update_listTape_lt (by simp), set_sandwich]
  rw [hm, htp] at hs; exact hs
private def B_goLeftWall1 : TMBlock := B_step id .left ;; B_moveWhile (· != .wall) .left
private def B_goLeftWall0 : TMBlock := B_goLeftWall1 ;; B_step id .left ;; B_moveWhile (· != .wall) .left
private def B_goRightBlankFromIn : TMBlock :=
  B_moveWhile (· != .wall) .right ;; B_step id .right ;; B_moveWhile (· != .blank) .right
private def B_appendBit (b : Bool) : TMBlock := B_writeMove (boolToTapeSym b) .right
private def B_appendBits : List Bool → TMBlock
  | [] => B_nop
  | b :: bs => B_appendBit b ;; B_appendBits bs
private theorem goLeftWall1_runs (S : ℕ) (mid : List SM73TapeSym) (out : List Bool)
    (hsp : (emitCells mid out).length < S) :
    BlockRunsTo B_goLeftWall1 S (emitCells mid out).length (listTape (emitCells mid out))
      (1 + mid.length) (listTape (emitCells mid out)) := by
  have h1 := BlockRunsTo.moveId S .left (listTape (emitCells mid out))
    (emitCells mid out).length (1 + mid.length + out.length)
    (by simp [emitCells, moveHeadNat]; omega) hsp (by simp [emitCells] at hsp; omega)
  have heq : emitCells mid out =
      ([SM73TapeSym.wall] ++ mid) ++ [SM73TapeSym.wall] ++ (out.map boolToTapeSym) ++ [] := by
    simp [emitCells, List.append_assoc]
  have hw := moveWhile_left_to_stop (cond := (· != .wall)) (S := S)
    ([SM73TapeSym.wall] ++ mid) .wall (out.map boolToTapeSym) [] (by decide)
    (fun a ha => bne_iff_ne.mpr (map_boolToTapeSym_not_special out ha).1)
    (by simp [emitCells] at hsp ⊢; omega)
  have hlen : ([SM73TapeSym.wall] ++ mid).length = 1 + mid.length := by simp; omega
  rw [← heq, hlen, List.length_map] at hw; exact BlockRunsTo.seq h1 hw
private theorem goLeftWall0_runs (S : ℕ) (mid : List SM73TapeSym) (out : List Bool)
    (hmid : ∀ a ∈ mid, a ≠ .wall) (hsp : (emitCells mid out).length < S) :
    BlockRunsTo B_goLeftWall0 S (emitCells mid out).length (listTape (emitCells mid out))
      0 (listTape (emitCells mid out)) := by
  have h1 := goLeftWall1_runs S mid out hsp
  have h2 := BlockRunsTo.moveId S .left (listTape (emitCells mid out))
    (1 + mid.length) mid.length (by simp [moveHeadNat])
    (by simp [emitCells] at hsp; omega) (by simp [emitCells] at hsp; omega)
  have heq : emitCells mid out =
      [] ++ [SM73TapeSym.wall] ++ mid ++ ([SM73TapeSym.wall] ++ out.map boolToTapeSym) := by
    simp [emitCells, List.append_assoc]
  have hw := moveWhile_left_to_stop (cond := (· != .wall)) (S := S)
    [] .wall mid ([SM73TapeSym.wall] ++ out.map boolToTapeSym) (by decide)
    (fun a ha => bne_iff_ne.mpr (hmid a ha))
    (by simp [emitCells] at hsp ⊢; omega)
  rw [← heq, List.length_nil, Nat.zero_add] at hw; exact BlockRunsTo.seq h1 (BlockRunsTo.seq h2 hw)
private theorem goRightBlankFromIn_runs (S : ℕ) (midL midR : List SM73TapeSym) (out : List Bool)
    (hmidR : ∀ a ∈ midR, a ≠ .wall) (hsp : (emitCells (midL ++ midR) out).length < S) :
    BlockRunsTo B_goRightBlankFromIn S (1 + midL.length)
      (listTape (emitCells (midL ++ midR) out))
      (emitCells (midL ++ midR) out).length
      (listTape (emitCells (midL ++ midR) out)) := by
  have heq1 : emitCells (midL ++ midR) out =
      ([SM73TapeSym.wall] ++ midL) ++ midR ++ [SM73TapeSym.wall] ++ out.map boolToTapeSym := by
    simp [emitCells, List.append_assoc]
  have hw1 := moveWhile_right_to_stop (cond := (· != .wall)) (S := S)
    ([SM73TapeSym.wall] ++ midL) midR .wall (out.map boolToTapeSym) (by decide)
    (fun a ha => bne_iff_ne.mpr (hmidR a ha))
    (by simp [emitCells] at hsp ⊢; omega)
  have hlen1 : ([SM73TapeSym.wall] ++ midL).length = 1 + midL.length := by simp; omega
  rw [← heq1, hlen1] at hw1
  have h2 := BlockRunsTo.moveId S .right (listTape (emitCells (midL ++ midR) out))
    (1 + midL.length + midR.length) (2 + midL.length + midR.length)
    (by simp [moveHeadNat]; omega)
    (by simp [emitCells] at hsp; omega) (by simp [emitCells] at hsp; omega)
  have heq3 : emitCells (midL ++ midR) out =
      ([SM73TapeSym.wall] ++ (midL ++ midR) ++ [SM73TapeSym.wall]) ++ out.map boolToTapeSym := by
    simp [emitCells, List.append_assoc]
  have hw3 := moveWhile_right_to_blank (cond := (· != .blank)) (S := S)
    ([SM73TapeSym.wall] ++ (midL ++ midR) ++ [SM73TapeSym.wall]) (out.map boolToTapeSym) (by decide)
    (fun a ha => bne_iff_ne.mpr (map_boolToTapeSym_not_special out ha).2.1)
    (by rw [← heq3]; exact hsp)
  have hlen3 : ([SM73TapeSym.wall] ++ (midL ++ midR) ++ [SM73TapeSym.wall]).length =
      2 + midL.length + midR.length := by simp; omega
  rw [← heq3, hlen3] at hw3; exact BlockRunsTo.seq hw1 (BlockRunsTo.seq h2 hw3)
private theorem appendBit_runs (S : ℕ) (mid : List SM73TapeSym) (out : List Bool) (b : Bool)
    (hsp : (emitCells mid (out ++ [b])).length < S) :
    BlockRunsTo (B_appendBit b) S (emitCells mid out).length (listTape (emitCells mid out))
      (emitCells mid (out ++ [b])).length (listTape (emitCells mid (out ++ [b]))) := by
  have hs := BlockRunsTo.writeMove (S := S) (h₀ := (emitCells mid out).length)
    (boolToTapeSym b) .right (listTape (emitCells mid out))
    (by simp [emitCells] at hsp ⊢; omega) (by simp [emitCells, moveHeadNat] at hsp ⊢; omega)
  rw [update_listTape_length] at hs
  have heq : emitCells mid out ++ [boolToTapeSym b] = emitCells mid (out ++ [b]) := by
    simp [emitCells, List.append_assoc]
  have hm : moveHeadNat (emitCells mid out).length .right = (emitCells mid (out ++ [b])).length := by
    simp [emitCells, moveHeadNat]; omega
  rw [heq, hm] at hs; exact hs
private theorem appendBits_runs (S : ℕ) (mid : List SM73TapeSym) :
    ∀ (bs out : List Bool), (emitCells mid (out ++ bs)).length < S →
      BlockRunsTo (B_appendBits bs) S (emitCells mid out).length (listTape (emitCells mid out))
        (emitCells mid (out ++ bs)).length (listTape (emitCells mid (out ++ bs)))
  | [], out, hsp => by
      simp only [List.append_nil] at hsp ⊢; exact BlockRunsTo.nop _ hsp
  | b :: bs, out, hsp => by
      have h1 := appendBit_runs S mid out b (by simp [emitCells] at hsp ⊢; omega)
      have h2 := appendBits_runs S mid bs (out ++ [b]) (by simpa [List.append_assoc] using hsp)
      rw [List.append_assoc] at h2; exact BlockRunsTo.seq h1 h2

/-! ### `B_initWalls` -/
private def B_carryRight (initBit : Bool) : TMBlock where
  Q := Bool
  qStart := initBit
  step := fun carry g =>
    match g with
    | .b1 => (some true, boolToTapeSym carry, .right)
    | .b0 => (some false, boolToTapeSym carry, .right)
    | _ => (none, boolToTapeSym carry, .right)
private theorem carryRight_runs (S : ℕ) : ∀ (xs : List Bool) (pre : List SM73TapeSym) (carry : Bool),
      pre.length + xs.length + 1 < S →
      BlockRunsTo (B_carryRight carry) S pre.length (listTape (pre ++ xs.map boolToTapeSym))
        (pre.length + xs.length + 1) (listTape (pre ++ (carry :: xs).map boolToTapeSym))
  | [], pre, carry, hsp => by
      simp only [List.map_nil, List.append_nil, List.length_nil, Nat.add_zero] at hsp ⊢
      refine ⟨1, le_refl 1, fun t ht => ?_, ?_, fun t ht => ?_⟩
      · obtain rfl : t = 0 := by omega
        rfl
      · simp [runBlockFrom, stepBlock, B_carryRight, moveHeadNat, update_listTape_length]
      · rcases Nat.eq_zero_or_pos t with rfl | _
        · dsimp [runBlockFrom]; omega
        · obtain rfl : t = 1 := by omega
          simp [runBlockFrom, stepBlock, B_carryRight, moveHeadNat]; omega
  | b :: xs, pre, carry, hsp => by
      let cells := pre ++ (b :: xs).map boolToTapeSym
      have hcell : listTape cells pre.length = boolToTapeSym b := by
        have hc : cells = pre ++ [boolToTapeSym b] ++ xs.map boolToTapeSym := by
          simp [cells, List.append_assoc]
        rw [hc, listTape_get_sandwich]
      have hupd : Function.update (listTape cells) pre.length (boolToTapeSym carry) =
          listTape ((pre ++ [boolToTapeSym carry]) ++ xs.map boolToTapeSym) := by
        have hc : cells = pre ++ [boolToTapeSym b] ++ xs.map boolToTapeSym := by
          simp [cells, List.append_assoc]
        rw [hc, update_listTape_lt (by simp), set_sandwich]
      obtain ⟨T, hT, hact, hexit, hsp_ih⟩ :=
        carryRight_runs S xs (pre ++ [boolToTapeSym carry]) b (by simp at hsp ⊢; omega)
      let init0 := (some (B_carryRight carry).qStart, pre.length, listTape cells)
      let init1 := (some (B_carryRight b).qStart, (pre ++ [boolToTapeSym carry]).length,
        listTape ((pre ++ [boolToTapeSym carry]) ++ xs.map boolToTapeSym))
      have h1 : runBlockFrom (B_carryRight carry) init0 1 = init1 := by
        dsimp only [runBlockFrom, stepBlock, B_carryRight, init0, init1]; rw [hcell]; cases b
        · change (some false, pre.length + 1,
            Function.update (listTape cells) pre.length (boolToTapeSym carry)) = _
          rw [hupd]; simp
        · change (some true, pre.length + 1,
            Function.update (listTape cells) pre.length (boolToTapeSym carry)) = _
          rw [hupd]; simp
      have hsame : ∀ u, runBlockFrom (B_carryRight carry) init1 u =
          runBlockFrom (B_carryRight b) init1 u := by
        intro u; induction u with
        | zero => rfl
        | succ u ihu =>
          dsimp only [runBlockFrom]; rw [ihu]
          rcases runBlockFrom (B_carryRight b) init1 u with ⟨_ | _, _, _⟩ <;> rfl
      refine ⟨1 + T, by omega, fun t ht => ?_, ?_, fun t ht => ?_⟩
      · rcases Nat.eq_zero_or_pos t with rfl | _
        · rfl
        · rw [show t = 1 + (t - 1) by omega, runBlockFrom_add, h1, hsame]
          exact hact (t - 1) (by omega)
      · rw [runBlockFrom_add, h1, hsame, hexit]
        have hl : (pre ++ [boolToTapeSym carry]).length + xs.length + 1 =
            pre.length + (b :: xs).length + 1 := by simp; omega
        have ht : pre ++ [boolToTapeSym carry] ++ (b :: xs).map boolToTapeSym =
            pre ++ (carry :: b :: xs).map boolToTapeSym := by simp [List.append_assoc]
        rw [hl, ht]; rfl
      · rcases Nat.eq_zero_or_pos t with rfl | _
        · dsimp [runBlockFrom, init0]; simp at hsp; omega
        · rw [show t = 1 + (t - 1) by omega, runBlockFrom_add, h1, hsame]
          exact hsp_ih (t - 1) (by omega)
private def B_initWalls : TMBlock := B_ifSym .b1 (B_writeMove .wall .right ;; B_carryRight true)
    (B_writeMove .wall .right ;; B_carryRight false) ;;
  B_writeMove .wall .right
private theorem initWalls_runs (S : ℕ) (M : SM73TM) (x : List Bool) (hx : 1 ≤ x.length)
    (hsp : (emitCells (x.map boolToTapeSym) []).length < S) :
    BlockRunsTo B_initWalls S 0 (initUnbounded M x).tape
      (emitCells (x.map boolToTapeSym) []).length
      (listTape (emitCells (x.map boolToTapeSym) [])) := by
  rw [initUnbounded_tape_eq_listTape]
  cases x with
  | nil => simp at hx
  | cons b0 xs =>
      have hsp' : xs.length + 3 < S := by simp [emitCells] at hsp; omega
      have hcell0 : listTape ((b0 :: xs).map boolToTapeSym) 0 = boolToTapeSym b0 :=
        listTape_get_sandwich [] (boolToTapeSym b0) (xs.map boolToTapeSym)
      have hw0 : BlockRunsTo (B_writeMove .wall .right) S 0
          (listTape ((b0 :: xs).map boolToTapeSym)) 1
          (listTape ([SM73TapeSym.wall] ++ xs.map boolToTapeSym)) := by
        have hs := BlockRunsTo.writeMove (S := S) (h₀ := 0) .wall .right
          (listTape ((b0 :: xs).map boolToTapeSym)) (by omega) (by simp [moveHeadNat]; omega)
        rw [update_listTape_lt (by simp)] at hs; exact hs
      have hcr := carryRight_runs S xs [SM73TapeSym.wall] b0 (by simp; omega)
      have hlen : [SM73TapeSym.wall].length + xs.length + 1 = xs.length + 2 := by simp; omega
      have hseq : BlockRunsTo (B_writeMove .wall .right ;; B_carryRight b0) S 0
          (listTape ((b0 :: xs).map boolToTapeSym)) (xs.length + 2)
          (listTape ([SM73TapeSym.wall] ++ (b0 :: xs).map boolToTapeSym)) := by
        rw [hlen] at hcr; exact BlockRunsTo.seq hw0 hcr
      have hbr : BlockRunsTo
          (B_ifSym .b1 (B_writeMove .wall .right ;; B_carryRight true)
            (B_writeMove .wall .right ;; B_carryRight false))
          S 0 (listTape ((b0 :: xs).map boolToTapeSym)) (xs.length + 2)
          (listTape ([SM73TapeSym.wall] ++ (b0 :: xs).map boolToTapeSym)) := by
        cases b0
        · exact BlockRunsTo.ifSym_ne (by rw [hcell0]; decide) hseq
        · exact BlockRunsTo.ifSym_eq (by rw [hcell0]; rfl) hseq
      have hlast : BlockRunsTo (B_writeMove .wall .right) S (xs.length + 2)
          (listTape ([SM73TapeSym.wall] ++ (b0 :: xs).map boolToTapeSym))
          (emitCells ((b0 :: xs).map boolToTapeSym) []).length
          (listTape (emitCells ((b0 :: xs).map boolToTapeSym) [])) := by
        have hlen1 : ([SM73TapeSym.wall] ++ (b0 :: xs).map boolToTapeSym).length = xs.length + 2 := by
          simp
        have hs := BlockRunsTo.writeMove (S := S)
          (h₀ := ([SM73TapeSym.wall] ++ (b0 :: xs).map boolToTapeSym).length) .wall .right
          (listTape ([SM73TapeSym.wall] ++ (b0 :: xs).map boolToTapeSym))
          (by rw [hlen1]; omega) (by rw [hlen1]; simp [moveHeadNat]; omega)
        rw [update_listTape_length, hlen1] at hs
        have hm : moveHeadNat (xs.length + 2) .right =
            (emitCells ((b0 :: xs).map boolToTapeSym) []).length := by
          simp [emitCells, moveHeadNat]
        have heq_e : [SM73TapeSym.wall] ++ (b0 :: xs).map boolToTapeSym ++ [SM73TapeSym.wall] =
            emitCells ((b0 :: xs).map boolToTapeSym) [] := by simp [emitCells]
        rw [hm, heq_e] at hs; exact hs
      exact BlockRunsTo.seq hbr hlast

/-! ### `B_repeatSpan` (`repeatAll`, `repeatBefore`, `repeatAfter`) -/
private def B_repeatSpanLoop (stopSym : SM73TapeSym) (bs : List Bool) : TMBlock := B_while (· != stopSym)
    (B_branchLeft3 fun g =>
      B_writeMove .sep .stay ;;
      B_goRightBlankFromIn ;;
      B_appendBits bs ;;
      B_goLeftWall1 ;;
      B_moveWhile (· != .sep) .left ;;
      B_writeMove g .right)
private theorem repeatSpanLoop_runs (S : ℕ) (stopSym : SM73TapeSym) (bs : List Bool) (rem : List SM73TapeSym)
    (hrem : (rem = [] ∧ stopSym = .wall) ∨
      (∃ sufR, rem = .m0 :: sufR ∧ stopSym = .m0 ∧ ValidLeft sufR)) :
    ∀ (curR preL : List SM73TapeSym) (out : List Bool),
      ValidLeft curR →
      (emitCells (preL ++ curR ++ rem) (out ++ (List.replicate curR.length bs).flatten)).length < S →
      BlockRunsTo (B_repeatSpanLoop stopSym bs) S (1 + preL.length)
        (listTape (emitCells (preL ++ curR ++ rem) out))
        (1 + preL.length + curR.length)
        (listTape (emitCells (preL ++ curR ++ rem) (out ++ (List.replicate curR.length bs).flatten)))
  | [], preL, out, _, hsp => by
      simp only [List.append_nil, List.length_nil, List.replicate_zero, List.flatten_nil, Nat.add_zero] at hsp ⊢
      have hcell : listTape (emitCells (preL ++ rem) out) (1 + preL.length) = stopSym := by
        rcases hrem with ⟨rfl, rfl⟩ | ⟨sufR, rfl, rfl, _⟩
        · have heq : emitCells (preL ++ []) out =
              ([SM73TapeSym.wall] ++ preL) ++ [SM73TapeSym.wall] ++ out.map boolToTapeSym := by
            simp [emitCells]
          have hlen : ([SM73TapeSym.wall] ++ preL).length = 1 + preL.length := by simp; omega
          rw [heq, ← hlen, listTape_get_sandwich]
        · simpa [List.append_assoc] using emitCells_get_mid preL .m0 sufR out
      exact BlockRunsTo.while_false _ (by rw [hcell]; simp) (by simp [emitCells] at hsp; omega)
  | g :: curR, preL, out, hcur, hsp => by
      have hg : g = .b0 ∨ g = .b1 ∨ g = .mSep := hcur g List.mem_cons_self
      have hcur' : ValidLeft curR := fun a ha => hcur a (List.mem_cons_of_mem _ ha)
      have hrem_nowall : ∀ a ∈ rem, a ≠ .wall := by
        intro a ha; rcases hrem with ⟨rfl, _⟩ | ⟨sufR, rfl, _, hsuf⟩
        · exact nomatch ha
        · rcases List.mem_cons.mp ha with rfl | hs
          · decide
          · exact (validLeft_not_special hsuf hs).1
      have hrem_nosep : ∀ a ∈ rem, a ≠ .sep := by
        intro a ha; rcases hrem with ⟨rfl, _⟩ | ⟨sufR, rfl, _, hsuf⟩
        · exact nomatch ha
        · rcases List.mem_cons.mp ha with rfl | hs
          · decide
          · exact (validLeft_not_special hsuf hs).2.2.1
      have hg_ne_stop : g ≠ stopSym := by
        rcases hrem with ⟨_, rfl⟩ | ⟨_, _, rfl, _⟩ <;> rcases hg with rfl | rfl | rfl <;> decide
      let midOrig := preL ++ [g] ++ (curR ++ rem); let midSep := preL ++ [SM73TapeSym.sep] ++ (curR ++ rem)
      have hm_eq : preL ++ (g :: curR) ++ rem = midOrig := by simp [midOrig, List.append_assoc]
      rw [hm_eq] at hsp ⊢
      have hsp0 : (emitCells midOrig out).length < S := by simp [emitCells, midOrig] at hsp ⊢; omega
      have hspB : (emitCells midSep (out ++ bs)).length < S := by
        simp [emitCells, midSep, midOrig, List.replicate_succ] at hsp ⊢; omega
      have hcell : listTape (emitCells midOrig out) (1 + preL.length) = g :=
        emitCells_get_mid preL g (curR ++ rem) out
      have hc : (listTape (emitCells midOrig out) (1 + preL.length) != stopSym) = true := by
        rw [hcell]; exact bne_iff_ne.mpr hg_ne_stop
      have hs1 := emitCells_write_mid S preL g .sep (curR ++ rem) out .stay (1 + preL.length) rfl hsp0
      have hs2 := goRightBlankFromIn_runs S preL (SM73TapeSym.sep :: (curR ++ rem)) out
        (fun a ha => by
          rcases List.mem_cons.mp ha with rfl | hcr
          · decide
          · rcases List.mem_append.mp hcr with hc' | hr'
            · exact (validLeft_not_special hcur' hc').1
            · exact hrem_nowall a hr')
        (by simp [emitCells, midOrig] at hsp0 ⊢; omega)
      have hs2' : BlockRunsTo B_goRightBlankFromIn S (1 + preL.length)
          (listTape (emitCells midSep out)) (emitCells midSep out).length
          (listTape (emitCells midSep out)) := by simpa [midSep, List.append_assoc] using hs2
      have hs3 := appendBits_runs S midSep bs out hspB; have hs4 := goLeftWall1_runs S midSep (out ++ bs) hspB
      have hs5 : BlockRunsTo (B_moveWhile (· != .sep) .left) S (1 + midSep.length)
          (listTape (emitCells midSep (out ++ bs))) (1 + preL.length)
          (listTape (emitCells midSep (out ++ bs))) := by
        have heq : emitCells midSep (out ++ bs) =
            ([SM73TapeSym.wall] ++ preL) ++ [SM73TapeSym.sep] ++
              (curR ++ rem ++ [SM73TapeSym.wall]) ++ (out ++ bs).map boolToTapeSym := by
          simp [emitCells, midSep, List.append_assoc]
        have hw := moveWhile_left_to_stop (cond := (· != .sep)) (S := S)
          ([SM73TapeSym.wall] ++ preL) .sep (curR ++ rem ++ [SM73TapeSym.wall])
          ((out ++ bs).map boolToTapeSym) (by decide)
          (fun a ha => bne_iff_ne.mpr (by
            simp only [List.mem_append, List.mem_singleton] at ha
            rcases ha with (hc' | hr') | rfl
            · exact (validLeft_not_special hcur' hc').2.2.1
            · exact hrem_nosep a hr'
            · decide))
          (by simp [emitCells, midSep] at hspB ⊢; omega)
        have hlen1 : ([SM73TapeSym.wall] ++ preL).length = 1 + preL.length := by simp; omega
        have hlen2 : (1 + preL.length) + (curR ++ rem ++ [SM73TapeSym.wall]).length = 1 + midSep.length := by
          simp [midSep]; omega
        rw [← heq, hlen1, hlen2] at hw; exact hw
      have hs6 := emitCells_write_mid S preL .sep g (curR ++ rem) (out ++ bs) .right
        (1 + (preL ++ [g]).length) (by simp [moveHeadNat]; omega) hspB
      have hbody : BlockRunsTo
          (B_branchLeft3 fun g' =>
            B_writeMove .sep .stay ;; B_goRightBlankFromIn ;; B_appendBits bs ;;
            B_goLeftWall1 ;; B_moveWhile (· != .sep) .left ;; B_writeMove g' .right)
          S (1 + preL.length) (listTape (emitCells midOrig out))
          (1 + (preL ++ [g]).length) (listTape (emitCells midOrig (out ++ bs))) := by
        refine BlockRunsTo.branchLeft3 _ (by rw [hcell]; exact hg) ?_; rw [hcell]
        exact BlockRunsTo.seq hs1 (BlockRunsTo.seq hs2' (BlockRunsTo.seq hs3
          (BlockRunsTo.seq hs4 (BlockRunsTo.seq hs5 hs6))))
      have hih := repeatSpanLoop_runs S stopSym bs rem hrem curR (preL ++ [g]) (out ++ bs)
        hcur' (by simpa [midOrig, List.replicate_succ, List.append_assoc] using hsp)
      have heq_m : (preL ++ [g]) ++ curR ++ rem = midOrig := by simp [midOrig, List.append_assoc]
      have hlen_p : 1 + (preL ++ [g]).length + curR.length = 1 + preL.length + (g :: curR).length := by
        simp; omega
      have hout_eq : (out ++ bs) ++ (List.replicate curR.length bs).flatten =
          out ++ (List.replicate (g :: curR).length bs).flatten := by
        simp [List.replicate_succ, List.append_assoc]
      rw [heq_m, hlen_p, hout_eq] at hih; exact BlockRunsTo.while_true hc hbody hih
private def B_repeatAll (bs : List Bool) : TMBlock :=
  B_goLeftWall0 ;; B_step id .right ;; B_repeatSpanLoop .wall bs ;; B_goRightBlankFromIn
private def B_repeatBefore (bs : List Bool) : TMBlock :=
  B_goLeftWall0 ;; B_step id .right ;; B_repeatSpanLoop .m0 bs ;; B_goRightBlankFromIn
private def B_repeatAfter (bs : List Bool) : TMBlock :=
  B_goLeftWall1 ;; B_moveWhile (· != .m0) .left ;; B_step id .right ;;
  B_repeatSpanLoop .wall bs ;; B_goRightBlankFromIn
private theorem repeatAll_runs (S : ℕ) (left : List SM73TapeSym) (out bs : List Bool) (hleft : ValidLeft left)
    (hsp : (emitCells left (out ++ (List.replicate left.length bs).flatten)).length < S) :
    BlockRunsTo (B_repeatAll bs) S (emitCells left out).length (listTape (emitCells left out))
      (emitCells left (out ++ (List.replicate left.length bs).flatten)).length
      (listTape (emitCells left (out ++ (List.replicate left.length bs).flatten))) := by
  have hsp0 : (emitCells left out).length < S := by simp [emitCells] at hsp ⊢; omega
  have h1 := goLeftWall0_runs S left out (fun a ha => (validLeft_not_special hleft ha).1) hsp0
  have h2 := BlockRunsTo.moveId S .right (listTape (emitCells left out)) 0 1 rfl
    (by simp [emitCells] at hsp0; omega) (by simp [emitCells] at hsp0; omega)
  have h3 := repeatSpanLoop_runs S .wall bs [] (Or.inl ⟨rfl, rfl⟩) left [] out
    hleft (by simpa using hsp)
  simp only [List.nil_append, List.append_nil, List.length_nil, Nat.add_zero] at h3
  have h4 := goRightBlankFromIn_runs S left [] (out ++ (List.replicate left.length bs).flatten)
    (fun _ h => nomatch h) (by simpa using hsp)
  simp only [List.append_nil] at h4; exact BlockRunsTo.seq h1 (BlockRunsTo.seq h2 (BlockRunsTo.seq h3 h4))
private theorem repeatBefore_runs (S : ℕ) (preL sufR : List SM73TapeSym) (out bs : List Bool)
    (hpre : ValidLeft preL) (hsuf : ValidLeft sufR)
    (hsp : (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR)
      (out ++ (List.replicate preL.length bs).flatten)).length < S) :
    BlockRunsTo (B_repeatBefore bs) S
      (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR) out).length
      (listTape (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR) out))
      (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR)
        (out ++ (List.replicate preL.length bs).flatten)).length
      (listTape (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR)
        (out ++ (List.replicate preL.length bs).flatten))) := by
  let mid := preL ++ [SM73TapeSym.m0] ++ sufR
  have hmid_nw : ∀ a ∈ mid, a ≠ .wall := fun a ha => by
    simp only [mid, List.mem_append, List.mem_singleton] at ha
    rcases ha with (hp | rfl) | hs
    · exact (validLeft_not_special hpre hp).1
    · decide
    · exact (validLeft_not_special hsuf hs).1
  have hsp0 : (emitCells mid out).length < S := by simp [emitCells, mid] at hsp ⊢; omega
  have h1 := goLeftWall0_runs S mid out hmid_nw hsp0
  have h2 := BlockRunsTo.moveId S .right (listTape (emitCells mid out)) 0 1 rfl
    (by simp [emitCells] at hsp0; omega) (by simp [emitCells] at hsp0; omega)
  have h3 := repeatSpanLoop_runs S .m0 bs (.m0 :: sufR) (Or.inr ⟨sufR, rfl, rfl, hsuf⟩)
    preL [] out hpre (by simpa [mid, List.append_assoc] using hsp)
  simp only [List.nil_append, List.length_nil, Nat.add_zero] at h3
  have heq_m : preL ++ (.m0 :: sufR) = mid := by simp [mid, List.append_assoc]
  rw [heq_m] at h3
  have h4 := goRightBlankFromIn_runs S preL (.m0 :: sufR)
    (out ++ (List.replicate preL.length bs).flatten)
    (fun a ha => by rcases List.mem_cons.mp ha with rfl | hs
                    · decide
                    · exact (validLeft_not_special hsuf hs).1)
    (by simpa [mid, List.append_assoc] using hsp)
  rw [heq_m] at h4; exact BlockRunsTo.seq h1 (BlockRunsTo.seq h2 (BlockRunsTo.seq h3 h4))
private theorem repeatAfter_runs (S : ℕ) (preL sufR : List SM73TapeSym) (out bs : List Bool) (hsuf : ValidLeft sufR)
    (hsp : (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR)
      (out ++ (List.replicate sufR.length bs).flatten)).length < S) :
    BlockRunsTo (B_repeatAfter bs) S
      (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR) out).length
      (listTape (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR) out))
      (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR)
        (out ++ (List.replicate sufR.length bs).flatten)).length
      (listTape (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR)
        (out ++ (List.replicate sufR.length bs).flatten))) := by
  let mid := preL ++ [SM73TapeSym.m0] ++ sufR
  have hsp0 : (emitCells mid out).length < S := by simp [emitCells, mid] at hsp ⊢; omega
  have h1 := goLeftWall1_runs S mid out hsp0
  have h2 : BlockRunsTo (B_moveWhile (· != .m0) .left) S (1 + mid.length)
      (listTape (emitCells mid out)) (1 + preL.length) (listTape (emitCells mid out)) := by
    have heq : emitCells mid out =
        ([SM73TapeSym.wall] ++ preL) ++ [SM73TapeSym.m0] ++
          (sufR ++ [SM73TapeSym.wall]) ++ out.map boolToTapeSym := by
      simp [emitCells, mid, List.append_assoc]
    have hw := moveWhile_left_to_stop (cond := (· != .m0)) (S := S)
      ([SM73TapeSym.wall] ++ preL) .m0 (sufR ++ [SM73TapeSym.wall]) (out.map boolToTapeSym) (by decide)
      (fun a ha => bne_iff_ne.mpr (by
        rcases List.mem_append.mp ha with hs | hw'
        · exact (validLeft_not_special hsuf hs).2.2.2
        · simp at hw'; subst hw'; decide))
      (by simp [emitCells, mid] at hsp0 ⊢; omega)
    have hlen1 : ([SM73TapeSym.wall] ++ preL).length = 1 + preL.length := by simp; omega
    have hlen2 : (1 + preL.length) + (sufR ++ [SM73TapeSym.wall]).length = 1 + mid.length := by
      simp [mid]; omega
    rw [← heq, hlen1, hlen2] at hw; exact hw
  have h3 := BlockRunsTo.moveId S .right (listTape (emitCells mid out))
    (1 + preL.length) (1 + (preL ++ [SM73TapeSym.m0]).length)
    (by simp [moveHeadNat]; omega)
    (by simp [emitCells, mid] at hsp0 ⊢; omega) (by simp [emitCells, mid] at hsp0 ⊢; omega)
  have h4 := repeatSpanLoop_runs S .wall bs [] (Or.inl ⟨rfl, rfl⟩)
    sufR (preL ++ [SM73TapeSym.m0]) out hsuf (by simpa [mid, List.append_assoc] using hsp)
  simp only [List.append_nil] at h4
  have heq_m : (preL ++ [SM73TapeSym.m0]) ++ sufR = mid := by simp [mid, List.append_assoc]
  have hlen_end : 1 + (preL ++ [SM73TapeSym.m0]).length + sufR.length = 1 + mid.length := by
    simp [mid]; omega
  rw [heq_m, hlen_end] at h4
  have h5 := goRightBlankFromIn_runs S mid []
    (out ++ (List.replicate sufR.length bs).flatten) (fun _ h => nomatch h)
    (by simpa [mid] using hsp)
  simp only [List.append_nil] at h5
  exact BlockRunsTo.seq h1 (BlockRunsTo.seq h2 (BlockRunsTo.seq h3 (BlockRunsTo.seq h4 h5)))

/-! ### `B_copyFixedChunk` (Supporting Optional `.m0` Mask via `unmaskSym`) -/
private def encChunk (c : List Bool) : List Bool := true :: (c.flatMap fun b => [true, b]) ++ [false]
private def encodeDiagInput (chunks : List (List Bool)) (pad : ℕ) : List Bool :=
  chunks.flatMap encChunk ++ [false] ++ List.replicate pad true
private def unmaskSym (m0Sym c : SM73TapeSym) : SM73TapeSym := if c == .m0 then m0Sym else c
private def ValidMidM0 (mid : List SM73TapeSym) : Prop := ∀ a ∈ mid, a = .b0 ∨ a = .b1 ∨ a = .m0
private theorem validMidM0_not_special {mid : List SM73TapeSym} (h : ValidMidM0 mid)
    {a : SM73TapeSym} (ha : a ∈ mid) :
    a ≠ .wall ∧ a ≠ .blank ∧ a ≠ .sep := by
  rcases h a ha with rfl | rfl | rfl <;> decide
private def B_skipOneChunk (m0Sym : SM73TapeSym) : TMBlock := B_step id .right ;;
  B_while (fun c => unmaskSym m0Sym c == .b1) (B_step id .right ;; B_step id .right) ;;
  B_step id .right
private def B_skipChunks (m0Sym : SM73TapeSym) : ℕ → TMBlock
  | 0 => B_nop
  | idx + 1 => B_skipOneChunk m0Sym ;; B_skipChunks m0Sym idx
private def B_emitAndRestore (orig : SM73TapeSym) (b : Bool) : TMBlock :=
  B_writeMove .sep .stay ;; B_goRightBlankFromIn ;; B_appendBit b ;;
  B_goLeftWall1 ;; B_moveWhile (· != .sep) .left ;; B_writeMove orig .right
private def B_copyCurrentChunk (m0Sym : SM73TapeSym) : TMBlock := B_step id .right ;;
  B_while (fun c => unmaskSym m0Sym c == .b1)
    (B_step id .right ;;
      B_ifSym .b1 (B_emitAndRestore .b1 true)
        (B_ifSym .b0 (B_emitAndRestore .b0 false)
          (B_emitAndRestore .m0 (m0Sym == .b1)))) ;;
  B_goRightBlankFromIn
private def B_copyFixedChunk (m0Sym : SM73TapeSym) (idx : ℕ) : TMBlock :=
  B_goLeftWall0 ;; B_step id .right ;; B_skipChunks m0Sym idx ;; B_copyCurrentChunk m0Sym
private theorem skipPairs_runs (S : ℕ) (m0Sym : SM73TapeSym) :
    ∀ (c : List Bool) (midPre midPairs midEndRest : List SM73TapeSym) (out : List Bool),
      midPairs.map (unmaskSym m0Sym) = (c.flatMap fun b => [true, b]).map boolToTapeSym →
      (∃ e0 midRest, midEndRest = e0 :: midRest ∧ unmaskSym m0Sym e0 = .b0) →
      (emitCells (midPre ++ midPairs ++ midEndRest) out).length < S →
      BlockRunsTo (B_while (fun sym => unmaskSym m0Sym sym == .b1)
        (B_step id .right ;; B_step id .right))
        S (1 + midPre.length) (listTape (emitCells (midPre ++ midPairs ++ midEndRest) out))
        (1 + midPre.length + midPairs.length)
        (listTape (emitCells (midPre ++ midPairs ++ midEndRest) out))
  | [], midPre, midPairs, midEndRest, out, hmap, hend, hsp => by
      rcases hend with ⟨e0, midRest, rfl, he0⟩
      simp only [List.flatMap_nil, List.map_nil, List.map_eq_nil_iff] at hmap
      subst hmap; simp only [List.append_nil, List.length_nil, Nat.add_zero] at hsp ⊢
      have hcell : listTape (emitCells (midPre ++ (e0 :: midRest)) out) (1 + midPre.length) = e0 := by
        simpa [List.append_assoc] using emitCells_get_mid midPre e0 midRest out
      exact BlockRunsTo.while_false _ (by rw [hcell, he0]; decide) (by simp [emitCells] at hsp; omega)
  | b :: c, midPre, midPairs, midEndRest, out, hmap, hend, hsp => by
      simp only [List.flatMap_cons, List.cons_append, List.map_cons] at hmap
      rcases midPairs with _ | ⟨s1, _ | ⟨s2, midPairs'⟩⟩
      · simp at hmap
      · simp at hmap
      · simp only [List.map_cons, List.cons.injEq] at hmap; obtain ⟨hs1, _, hmap'⟩ := hmap
        let cells := emitCells (midPre ++ (s1 :: s2 :: midPairs') ++ midEndRest) out
        have hcell : listTape cells (1 + midPre.length) = s1 := by
          simpa [cells, List.append_assoc] using emitCells_get_mid midPre s1 (s2 :: midPairs' ++ midEndRest) out
        have hc : (unmaskSym m0Sym (listTape cells (1 + midPre.length)) == .b1) = true := by
          rw [hcell, hs1]; rfl
        have hstep1 := BlockRunsTo.moveId S .right (listTape cells)
          (1 + midPre.length) (1 + midPre.length + 1) rfl
          (by simp [emitCells] at hsp ⊢; omega) (by simp [emitCells] at hsp ⊢; omega)
        have hstep2 := BlockRunsTo.moveId S .right (listTape cells)
          (1 + midPre.length + 1) (1 + (midPre ++ [s1, s2]).length)
          (by simp [moveHeadNat]; omega)
          (by simp [emitCells] at hsp ⊢; omega) (by simp [emitCells] at hsp ⊢; omega)
        have hih := skipPairs_runs S m0Sym c (midPre ++ [s1, s2]) midPairs' midEndRest out
          hmap' hend (by simpa [cells, List.append_assoc] using hsp)
        have heq_c : emitCells ((midPre ++ [s1, s2]) ++ midPairs' ++ midEndRest) out = cells := by
          simp [cells, List.append_assoc]
        have hlen_p : 1 + (midPre ++ [s1, s2]).length + midPairs'.length =
            1 + midPre.length + (s1 :: s2 :: midPairs').length := by simp; omega
        rw [heq_c, hlen_p] at hih; exact BlockRunsTo.while_true hc (BlockRunsTo.seq hstep1 hstep2) hih
private theorem skipOneChunk_runs (S : ℕ) (m0Sym : SM73TapeSym) (c : List Bool)
    (midPre midChunk midRest : List SM73TapeSym) (out : List Bool)
    (hchunk : midChunk.map (unmaskSym m0Sym) = (encChunk c).map boolToTapeSym)
    (hsp : (emitCells (midPre ++ midChunk ++ midRest) out).length < S) :
    BlockRunsTo (B_skipOneChunk m0Sym) S (1 + midPre.length)
      (listTape (emitCells (midPre ++ midChunk ++ midRest) out))
      (1 + (midPre ++ midChunk).length)
      (listTape (emitCells (midPre ++ midChunk ++ midRest) out)) := by
  simp only [encChunk, List.cons_append, List.map_cons, List.map_append] at hchunk
  rcases midChunk with _ | ⟨sStart, midChunk1⟩
  · simp at hchunk
  · simp only [List.map_cons, List.cons.injEq] at hchunk; obtain ⟨_, hchunk1⟩ := hchunk
    obtain ⟨midPairs, midEnd, rfl, hmapP, hmapE⟩ := List.map_eq_append_iff.mp hchunk1
    rcases midEnd with _ | ⟨e0, _ | _⟩
    · simp at hmapE
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmapE
      let cells := emitCells (midPre ++ (sStart :: (midPairs ++ [e0])) ++ midRest) out
      have h1 := BlockRunsTo.moveId S .right (listTape cells)
        (1 + midPre.length) (1 + (midPre ++ [sStart]).length)
        (by simp [moveHeadNat]; omega)
        (by simp [emitCells] at hsp ⊢; omega) (by simp [emitCells] at hsp ⊢; omega)
      have h2 := skipPairs_runs S m0Sym c (midPre ++ [sStart]) midPairs (e0 :: midRest) out
        hmapP ⟨e0, midRest, rfl, hmapE⟩ (by simpa [cells, List.append_assoc] using hsp)
      have heq_c : emitCells ((midPre ++ [sStart]) ++ midPairs ++ (e0 :: midRest)) out = cells := by
        simp [cells, List.append_assoc]
      rw [heq_c] at h2
      have h3 := BlockRunsTo.moveId S .right (listTape cells)
        (1 + (midPre ++ [sStart]).length + midPairs.length)
        (1 + (midPre ++ (sStart :: (midPairs ++ [e0]))).length)
        (by simp [moveHeadNat]; omega)
        (by simp [emitCells] at hsp ⊢; omega) (by simp [emitCells] at hsp ⊢; omega)
      exact BlockRunsTo.seq h1 (BlockRunsTo.seq h2 h3)
    · simp at hmapE
private theorem skipChunks_runs (S : ℕ) (m0Sym : SM73TapeSym) :
    ∀ (cs : List (List Bool)) (midPre midCs midRest : List SM73TapeSym) (out : List Bool),
      midCs.map (unmaskSym m0Sym) = (cs.flatMap encChunk).map boolToTapeSym →
      (emitCells (midPre ++ midCs ++ midRest) out).length < S →
      BlockRunsTo (B_skipChunks m0Sym cs.length) S (1 + midPre.length)
        (listTape (emitCells (midPre ++ midCs ++ midRest) out))
        (1 + (midPre ++ midCs).length)
        (listTape (emitCells (midPre ++ midCs ++ midRest) out))
  | [], midPre, midCs, midRest, out, hmap, hsp => by
      simp only [List.flatMap_nil, List.map_nil, List.map_eq_nil_iff] at hmap
      subst hmap; simp only [List.append_nil] at hsp ⊢; exact BlockRunsTo.nop _ (by simp [emitCells] at hsp; omega)
  | c :: cs, midPre, midCs, midRest, out, hmap, hsp => by
      simp only [List.flatMap_cons, List.map_append] at hmap
      obtain ⟨midC, midCs', rfl, hmapC, hmapCs⟩ := List.map_eq_append_iff.mp hmap
      have h1 := skipOneChunk_runs S m0Sym c midPre midC (midCs' ++ midRest) out
        hmapC (by simpa [List.append_assoc] using hsp)
      have h2 := skipChunks_runs S m0Sym cs (midPre ++ midC) midCs' midRest out
        hmapCs (by simpa [List.append_assoc] using hsp)
      have heq1 : midPre ++ midC ++ (midCs' ++ midRest) = midPre ++ (midC ++ midCs') ++ midRest := by
        simp [List.append_assoc]
      have heq2 : (midPre ++ midC) ++ midCs' ++ midRest = midPre ++ (midC ++ midCs') ++ midRest := by
        simp [List.append_assoc]
      rw [heq1] at h1; rw [heq2, List.append_assoc midPre midC midCs'] at h2; exact BlockRunsTo.seq h1 h2
private theorem emitAndRestore_runs (S : ℕ) (orig : SM73TapeSym) (b : Bool)
    (midL midR : List SM73TapeSym) (out : List Bool)
    (_hcell_orig : orig ≠ .wall ∧ orig ≠ .sep)
    (hmidR : ∀ a ∈ midR, a ≠ .wall ∧ a ≠ .sep)
    (hsp : (emitCells (midL ++ [orig] ++ midR) (out ++ [b])).length < S) :
    BlockRunsTo (B_emitAndRestore orig b) S (1 + midL.length)
      (listTape (emitCells (midL ++ [orig] ++ midR) out))
      (1 + (midL ++ [orig]).length)
      (listTape (emitCells (midL ++ [orig] ++ midR) (out ++ [b]))) := by
  let midOrig := midL ++ [orig] ++ midR; let midSep := midL ++ [SM73TapeSym.sep] ++ midR
  have hsp0 : (emitCells midOrig out).length < S := by simp [emitCells, midOrig] at hsp ⊢; omega
  have hspB : (emitCells midSep (out ++ [b])).length < S := by
    simp [emitCells, midSep] at hsp ⊢; omega
  have hs1 := emitCells_write_mid S midL orig .sep midR out .stay (1 + midL.length) rfl hsp0
  have hs2 := goRightBlankFromIn_runs S midL (.sep :: midR) out
    (fun a ha => by rcases List.mem_cons.mp ha with rfl | hm
                    · decide
                    · exact (hmidR a hm).1)
    (by simp [emitCells, midOrig] at hsp0 ⊢; omega)
  have hs2' : BlockRunsTo B_goRightBlankFromIn S (1 + midL.length)
      (listTape (emitCells midSep out)) (emitCells midSep out).length
      (listTape (emitCells midSep out)) := by simpa [midSep, List.append_assoc] using hs2
  have hs3 := appendBit_runs S midSep out b hspB; have hs4 := goLeftWall1_runs S midSep (out ++ [b]) hspB
  have hs5 : BlockRunsTo (B_moveWhile (· != .sep) .left) S (1 + midSep.length)
      (listTape (emitCells midSep (out ++ [b]))) (1 + midL.length)
      (listTape (emitCells midSep (out ++ [b]))) := by
    have heq : emitCells midSep (out ++ [b]) =
        ([SM73TapeSym.wall] ++ midL) ++ [SM73TapeSym.sep] ++
          (midR ++ [SM73TapeSym.wall]) ++ (out ++ [b]).map boolToTapeSym := by
      simp [emitCells, midSep, List.append_assoc]
    have hw := moveWhile_left_to_stop (cond := (· != .sep)) (S := S)
      ([SM73TapeSym.wall] ++ midL) .sep (midR ++ [SM73TapeSym.wall])
      ((out ++ [b]).map boolToTapeSym) (by decide)
      (fun a ha => bne_iff_ne.mpr (by
        rcases List.mem_append.mp ha with hm | hw'
        · exact (hmidR a hm).2
        · simp at hw'; subst hw'; decide))
      (by simp [emitCells, midSep] at hspB ⊢; omega)
    have hlen1 : ([SM73TapeSym.wall] ++ midL).length = 1 + midL.length := by simp; omega
    have hlen2 : (1 + midL.length) + (midR ++ [SM73TapeSym.wall]).length = 1 + midSep.length := by
      simp [midSep]; omega
    rw [← heq, hlen1, hlen2] at hw; exact hw
  have hs6 := emitCells_write_mid S midL .sep orig midR (out ++ [b]) .right
    (1 + (midL ++ [orig]).length) (by simp [moveHeadNat]; omega) hspB
  exact BlockRunsTo.seq hs1 (BlockRunsTo.seq hs2' (BlockRunsTo.seq hs3
    (BlockRunsTo.seq hs4 (BlockRunsTo.seq hs5 hs6))))
private theorem copyPairs_runs (S : ℕ) (m0Sym : SM73TapeSym) :
    ∀ (c : List Bool) (midPre midPairs midEndRest : List SM73TapeSym) (out : List Bool),
      ValidMidM0 (midPairs ++ midEndRest) →
      midPairs.map (unmaskSym m0Sym) = (c.flatMap fun b => [true, b]).map boolToTapeSym →
      (∃ e0 midRest, midEndRest = e0 :: midRest ∧ unmaskSym m0Sym e0 = .b0) →
      (emitCells (midPre ++ midPairs ++ midEndRest) (out ++ c)).length < S →
      BlockRunsTo
        (B_while (fun sym => unmaskSym m0Sym sym == .b1)
          (B_step id .right ;;
            B_ifSym .b1 (B_emitAndRestore .b1 true)
              (B_ifSym .b0 (B_emitAndRestore .b0 false)
                (B_emitAndRestore .m0 (m0Sym == .b1)))))
        S (1 + midPre.length) (listTape (emitCells (midPre ++ midPairs ++ midEndRest) out))
        (1 + midPre.length + midPairs.length)
        (listTape (emitCells (midPre ++ midPairs ++ midEndRest) (out ++ c)))
  | [], midPre, midPairs, midEndRest, out, _, hmap, hend, hsp => by
      rcases hend with ⟨e0, midRest, rfl, he0⟩
      simp only [List.flatMap_nil, List.map_nil, List.map_eq_nil_iff] at hmap
      subst hmap; simp only [List.append_nil, List.length_nil, Nat.add_zero] at hsp ⊢
      have hcell : listTape (emitCells (midPre ++ (e0 :: midRest)) out) (1 + midPre.length) = e0 := by
        simpa [List.append_assoc] using emitCells_get_mid midPre e0 midRest out
      exact BlockRunsTo.while_false _ (by rw [hcell, he0]; decide) (by simp [emitCells] at hsp; omega)
  | b :: c, midPre, midPairs, midEndRest, out, hval, hmap, hend, hsp => by
      simp only [List.flatMap_cons, List.cons_append, List.map_cons] at hmap
      rcases midPairs with _ | ⟨s1, _ | ⟨s2, midPairs'⟩⟩
      · simp at hmap
      · simp at hmap
      · simp only [List.map_cons, List.cons.injEq] at hmap; obtain ⟨hs1, hs2, hmap'⟩ := hmap
        let midAll := midPre ++ (s1 :: s2 :: midPairs') ++ midEndRest
        have hsp0 : (emitCells midAll out).length < S := by simp [emitCells, midAll] at hsp ⊢; omega
        have hsp1 : (emitCells midAll (out ++ [b])).length < S := by
          simp [emitCells, midAll] at hsp ⊢; omega
        have hcell1 : listTape (emitCells midAll out) (1 + midPre.length) = s1 := by
          simpa [midAll, List.append_assoc] using
            emitCells_get_mid midPre s1 (s2 :: midPairs' ++ midEndRest) out
        have hc : (unmaskSym m0Sym (listTape (emitCells midAll out) (1 + midPre.length)) == .b1) = true := by
          rw [hcell1, hs1]; rfl
        have hstep1 := BlockRunsTo.moveId S .right (listTape (emitCells midAll out))
          (1 + midPre.length) (1 + (midPre ++ [s1]).length)
          (by simp [moveHeadNat]; omega)
          (by simp [emitCells, midAll] at hsp0 ⊢; omega) (by simp [emitCells, midAll] at hsp0 ⊢; omega)
        have hs2_val : s2 = .b0 ∨ s2 = .b1 ∨ s2 = .m0 := hval s2 (by simp)
        have hrest_ns : ∀ a ∈ midPairs' ++ midEndRest, a ≠ .wall ∧ a ≠ .sep := fun a ha => by
          have hv := validMidM0_not_special hval (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha))
          exact ⟨hv.1, hv.2.2⟩
        have heq_m2 : (midPre ++ [s1]) ++ [s2] ++ (midPairs' ++ midEndRest) = midAll := by
          simp [midAll, List.append_assoc]
        have hcell2 : listTape (emitCells midAll out) (1 + (midPre ++ [s1]).length) = s2 := by
          rw [← heq_m2]; exact emitCells_get_mid (midPre ++ [s1]) s2 (midPairs' ++ midEndRest) out
        have hlen_m2 : 1 + ((midPre ++ [s1]) ++ [s2]).length = 1 + (midPre ++ [s1, s2]).length := by
          simp
        have hbranch : BlockRunsTo
            (B_ifSym .b1 (B_emitAndRestore .b1 true)
              (B_ifSym .b0 (B_emitAndRestore .b0 false)
                (B_emitAndRestore .m0 (m0Sym == .b1))))
            S (1 + (midPre ++ [s1]).length) (listTape (emitCells midAll out))
            (1 + (midPre ++ [s1, s2]).length) (listTape (emitCells midAll (out ++ [b]))) := by
          rcases hs2_val with rfl | rfl | rfl
          · have hb_eq : b = false := by cases b <;> simp [unmaskSym, boolToTapeSym] at hs2; rfl
            subst hb_eq
            have her := emitAndRestore_runs S .b0 false (midPre ++ [s1])
              (midPairs' ++ midEndRest) out ⟨by decide, by decide⟩ hrest_ns
              (by rw [heq_m2]; exact hsp1)
            rw [heq_m2, hlen_m2] at her
            exact BlockRunsTo.ifSym_ne (by rw [hcell2]; decide)
              (BlockRunsTo.ifSym_eq hcell2 her)
          · have hb_eq : b = true := by cases b <;> simp [unmaskSym, boolToTapeSym] at hs2; rfl
            subst hb_eq
            have her := emitAndRestore_runs S .b1 true (midPre ++ [s1])
              (midPairs' ++ midEndRest) out ⟨by decide, by decide⟩ hrest_ns
              (by rw [heq_m2]; exact hsp1)
            rw [heq_m2, hlen_m2] at her; exact BlockRunsTo.ifSym_eq hcell2 her
          · have hb_eq : (m0Sym == .b1) = b := by
              simp only [unmaskSym, beq_self_eq_true, ↓reduceIte] at hs2; rw [hs2]; cases b <;> rfl
            rw [hb_eq]
            have her := emitAndRestore_runs S .m0 b (midPre ++ [s1])
              (midPairs' ++ midEndRest) out ⟨by decide, by decide⟩ hrest_ns
              (by rw [heq_m2]; exact hsp1)
            rw [heq_m2, hlen_m2] at her
            exact BlockRunsTo.ifSym_ne (by rw [hcell2]; decide)
              (BlockRunsTo.ifSym_ne (by rw [hcell2]; decide) her)
        have hih := copyPairs_runs S m0Sym c (midPre ++ [s1, s2]) midPairs' midEndRest (out ++ [b])
          (fun a ha => hval a (by simp [ha])) hmap' hend
          (by simpa [midAll, List.append_assoc] using hsp)
        have heq_m3 : (midPre ++ [s1, s2]) ++ midPairs' ++ midEndRest = midAll := by
          simp [midAll, List.append_assoc]
        have hlen_m3 : 1 + (midPre ++ [s1, s2]).length + midPairs'.length =
            1 + midPre.length + (s1 :: s2 :: midPairs').length := by simp; omega
        rw [heq_m3, hlen_m3, List.append_assoc] at hih
        exact BlockRunsTo.while_true hc (BlockRunsTo.seq hstep1 hbranch) hih
private theorem copyFixedChunk_runs (S : ℕ) (m0Sym : SM73TapeSym) (idx : ℕ)
    (chunks : List (List Bool)) (mid : List SM73TapeSym) (restSym : List SM73TapeSym) (out : List Bool)
    (hidx : idx < chunks.length)
    (hmid_val : ValidMidM0 mid)
    (hmap : mid.map (unmaskSym m0Sym) =
      ((chunks.take (idx + 1)).flatMap encChunk).map boolToTapeSym ++ restSym)
    (hsp : (emitCells mid (out ++ chunks.getD idx [])).length < S) :
    BlockRunsTo (B_copyFixedChunk m0Sym idx) S (emitCells mid out).length
      (listTape (emitCells mid out))
      (emitCells mid (out ++ chunks.getD idx [])).length
      (listTape (emitCells mid (out ++ chunks.getD idx []))) := by
  have htake_succ : chunks.take (idx + 1) = chunks.take idx ++ [chunks[idx]] :=
    List.take_succ_eq_append_getElem hidx
  have hgetD : chunks.getD idx [] = chunks[idx] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
  rw [hgetD] at hsp ⊢
  rw [htake_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_append] at hmap
  obtain ⟨midPreC, midRest, rfl, hmapPreC, _⟩ := List.map_eq_append_iff.mp hmap
  obtain ⟨midPre, midChunk, rfl, hmapPre, hmapChunk⟩ := List.map_eq_append_iff.mp hmapPreC
  let midAll := (midPre ++ midChunk) ++ midRest
  have hsp0 : (emitCells midAll out).length < S := by simp [emitCells, midAll] at hsp ⊢; omega
  have h1 := goLeftWall0_runs S midAll out
    (fun a ha => (validMidM0_not_special hmid_val ha).1) hsp0
  have h2 := BlockRunsTo.moveId S .right (listTape (emitCells midAll out)) 0 1 rfl
    (by simp [emitCells] at hsp0; omega) (by simp [emitCells] at hsp0; omega)
  have hlen_ti : (chunks.take idx).length = idx := List.length_take_of_le (le_of_lt hidx)
  have h3 := skipChunks_runs S m0Sym (chunks.take idx) [] midPre (midChunk ++ midRest) out
    hmapPre (by simpa [midAll, List.append_assoc] using hsp0)
  rw [hlen_ti] at h3; simp only [List.nil_append] at h3
  have heq_m3 : midPre ++ (midChunk ++ midRest) = midAll := by simp [midAll, List.append_assoc]
  rw [heq_m3] at h3; simp only [encChunk, List.cons_append, List.map_cons, List.map_append] at hmapChunk
  rcases midChunk with _ | ⟨sStart, midChunk1⟩
  · simp at hmapChunk
  · simp only [List.map_cons, List.cons.injEq] at hmapChunk; obtain ⟨_, hchunk1⟩ := hmapChunk
    obtain ⟨midPairs, midEnd, rfl, hmapP, hmapE⟩ := List.map_eq_append_iff.mp hchunk1
    rcases midEnd with _ | ⟨e0, _ | _⟩
    · simp at hmapE
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmapE
      have hstep_c := BlockRunsTo.moveId S .right (listTape (emitCells midAll out))
        (1 + midPre.length) (1 + (midPre ++ [sStart]).length)
        (by simp [moveHeadNat]; omega)
        (by simp [emitCells, midAll] at hsp0 ⊢; omega) (by simp [emitCells, midAll] at hsp0 ⊢; omega)
      have hcp := copyPairs_runs S m0Sym chunks[idx] (midPre ++ [sStart])
        midPairs (e0 :: midRest) out
        (fun a ha => hmid_val a (by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto))
        hmapP ⟨e0, midRest, rfl, hmapE⟩
        (by simpa [midAll, List.append_assoc] using hsp)
      have heq_mc : (midPre ++ [sStart]) ++ midPairs ++ (e0 :: midRest) = midAll := by
        simp [midAll, List.append_assoc]
      rw [heq_mc] at hcp
      have hfin := goRightBlankFromIn_runs S
        ((midPre ++ [sStart]) ++ midPairs) (e0 :: midRest) (out ++ chunks[idx])
        (fun a ha => (validMidM0_not_special hmid_val
          (by simp only [List.mem_append, List.mem_cons] at ha ⊢; tauto)).1)
        (by simpa [heq_mc] using hsp)
      rw [heq_mc, List.length_append] at hfin
      have hlen_f : 1 + ((midPre ++ [sStart]).length + midPairs.length) =
          1 + (midPre ++ [sStart]).length + midPairs.length := by omega
      rw [hlen_f] at hfin
      have hcopy : BlockRunsTo (B_copyCurrentChunk m0Sym) S (1 + midPre.length)
          (listTape (emitCells midAll out))
          (emitCells midAll (out ++ chunks[idx])).length
          (listTape (emitCells midAll (out ++ chunks[idx]))) :=
        BlockRunsTo.seq hstep_c (BlockRunsTo.seq hcp hfin)
      exact BlockRunsTo.seq h1 (BlockRunsTo.seq h2 (BlockRunsTo.seq h3 hcopy))
    · simp at hmapE

/-! ### `B_outerLoopM` and `compileEmitProg` -/
private def compileInnerOp (m0Sym : SM73TapeSym) : EmitOpInner → TMBlock
  | .lit bs => B_appendBits bs
  | .repeatBefore bs => B_repeatBefore bs
  | .repeatAfter bs => B_repeatAfter bs
  | .fixedChunk idx => B_copyFixedChunk m0Sym idx
private def compileInnerList (m0Sym : SM73TapeSym) : List EmitOpInner → TMBlock
  | [] => B_nop
  | op :: ops => compileInnerOp m0Sym op ;; compileInnerList m0Sym ops
private def B_oneOuterIter (isFirst : Bool) (body : Bool → Bool → Bool → List EmitOpInner) : TMBlock :=
  B_branchLeft3 fun g =>
    B_writeMove .m0 .right ;;
    B_ifSym .wall
      (B_step id .right ;; B_moveWhile (· != .blank) .right ;;
        compileInnerList g (body isFirst true (g == .b1)))
      (B_goRightBlankFromIn ;;
        compileInnerList g (body isFirst false (g == .b1))) ;;
    B_goLeftWall1 ;; B_moveWhile (· != .m0) .left ;; B_writeMove g .right
private def B_outerLoopM (body : Bool → Bool → Bool → List EmitOpInner) : TMBlock :=
  B_goLeftWall0 ;; B_step id .right ;; B_oneOuterIter true body ;;
  B_while (· != .wall) (B_oneOuterIter false body) ;;
  B_step id .right ;; B_moveWhile (· != .blank) .right
private def compileEmitProg : EmitProg → TMBlock
  | .nop => B_nop
  | .seq p₁ p₂ => compileEmitProg p₁ ;; compileEmitProg p₂
  | .lit bs => B_appendBits bs
  | .repeatAll bs => B_repeatAll bs
  | .fixedChunk idx => B_copyFixedChunk .b0 idx
  | .loopM body => B_outerLoopM body
private theorem compileInnerList_runs (S : ℕ) (m0Sym : SM73TapeSym) (chunks : List (List Bool))
    (preL sufR : List SM73TapeSym)
    (hpre : ValidLeft preL) (hsuf : ValidLeft sufR) :
    ∀ (ops : List EmitOpInner) (out : List Bool),
      (∀ idx, EmitOpInner.fixedChunk idx ∈ ops →
        idx < chunks.length ∧ ValidMidM0 (preL ++ [SM73TapeSym.m0] ++ sufR) ∧
        ∃ restSym, (preL ++ [SM73TapeSym.m0] ++ sufR).map (unmaskSym m0Sym) =
          ((chunks.take (idx + 1)).flatMap encChunk).map boolToTapeSym ++ restSym) →
      (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR)
        (out ++ (ops.map (EmitOpInner.eval chunks (preL.length + 1 + sufR.length) preL.length)).flatten)).length < S →
      BlockRunsTo (compileInnerList m0Sym ops) S
        (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR) out).length
        (listTape (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR) out))
        (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR)
          (out ++ (ops.map (EmitOpInner.eval chunks (preL.length + 1 + sufR.length) preL.length)).flatten)).length
        (listTape (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR)
          (out ++ (ops.map (EmitOpInner.eval chunks (preL.length + 1 + sufR.length) preL.length)).flatten)))
  | [], out, _, hsp => by
      simp only [List.map_nil, List.flatten_nil, List.append_nil] at hsp ⊢; exact BlockRunsTo.nop _ hsp
  | op :: ops, out, hfc, hsp => by
      let ev := EmitOpInner.eval chunks (preL.length + 1 + sufR.length) preL.length op
      have hsp1 : (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR) (out ++ ev)).length < S := by
        simp [emitCells, ev] at hsp ⊢; omega
      have h1 : BlockRunsTo (compileInnerOp m0Sym op) S
          (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR) out).length
          (listTape (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR) out))
          (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR) (out ++ ev)).length
          (listTape (emitCells (preL ++ [SM73TapeSym.m0] ++ sufR) (out ++ ev))) := by
        rcases op with bs | bs | bs | idx
        · exact appendBits_runs S _ bs out hsp1
        · exact repeatBefore_runs S preL sufR out bs hpre hsuf hsp1
        · have hsub : preL.length + 1 + sufR.length - 1 - preL.length = sufR.length := by omega
          dsimp only [compileInnerOp, ev, EmitOpInner.eval] at hsp1 ⊢; rw [hsub] at hsp1 ⊢
          exact repeatAfter_runs S preL sufR out bs hsuf hsp1
        · obtain ⟨hidx, hmv, restSym, hmap⟩ := hfc idx List.mem_cons_self
          exact copyFixedChunk_runs S m0Sym idx chunks _ restSym out hidx hmv hmap hsp1
      have h2 := compileInnerList_runs S m0Sym chunks preL sufR hpre hsuf ops (out ++ ev)
        (fun idx hm => hfc idx (List.mem_cons_of_mem _ hm))
        (by simpa [ev, List.append_assoc] using hsp)
      have hout_eq : (out ++ ev) ++
          (ops.map (EmitOpInner.eval chunks (preL.length + 1 + sufR.length) preL.length)).flatten =
          out ++ ((op :: ops).map
            (EmitOpInner.eval chunks (preL.length + 1 + sufR.length) preL.length)).flatten := by
        simp [ev, List.append_assoc]
      rw [hout_eq] at h2; exact BlockRunsTo.seq h1 h2
private theorem oneOuterIter_runs (S : ℕ) (isFirst : Bool) (body : Bool → Bool → Bool → List EmitOpInner)
    (chunks : List (List Bool)) (preL : List SM73TapeSym) (g : SM73TapeSym)
    (sufR : List SM73TapeSym) (out : List Bool)
    (hpre : ValidLeft preL) (hg : g = .b0 ∨ g = .b1 ∨ g = .mSep) (hsuf : ValidLeft sufR)
    (hfc : ∀ idx, EmitOpInner.fixedChunk idx ∈ body isFirst (sufR.isEmpty) (g == .b1) →
      idx < chunks.length ∧ ValidMidM0 (preL ++ [SM73TapeSym.m0] ++ sufR) ∧
      ∃ restSym, (preL ++ [SM73TapeSym.m0] ++ sufR).map (unmaskSym g) =
        ((chunks.take (idx + 1)).flatMap encChunk).map boolToTapeSym ++ restSym)
    (hsp : (emitCells (preL ++ [g] ++ sufR)
      (out ++ ((body isFirst sufR.isEmpty (g == .b1)).map
        (EmitOpInner.eval chunks (preL.length + 1 + sufR.length) preL.length)).flatten)).length < S) :
    BlockRunsTo (B_oneOuterIter isFirst body) S (1 + preL.length)
      (listTape (emitCells (preL ++ [g] ++ sufR) out))
      (1 + (preL ++ [g]).length)
      (listTape (emitCells (preL ++ [g] ++ sufR)
        (out ++ ((body isFirst sufR.isEmpty (g == .b1)).map
          (EmitOpInner.eval chunks (preL.length + 1 + sufR.length) preL.length)).flatten))) := by
  let midOrig := preL ++ [g] ++ sufR; let midM0 := preL ++ [SM73TapeSym.m0] ++ sufR
  let ev := ((body isFirst sufR.isEmpty (g == .b1)).map
    (EmitOpInner.eval chunks (preL.length + 1 + sufR.length) preL.length)).flatten
  have hsp0 : (emitCells midOrig out).length < S := by simp [emitCells, midOrig] at hsp ⊢; omega
  have hspE : (emitCells midM0 (out ++ ev)).length < S := by
    simp [emitCells, midM0, ev] at hsp ⊢; omega
  have hcell : listTape (emitCells midOrig out) (1 + preL.length) = g :=
    emitCells_get_mid preL g sufR out
  refine BlockRunsTo.branchLeft3 _ (by rw [hcell]; exact hg) ?_; rw [hcell]
  have hs1 := emitCells_write_mid S preL g .m0 sufR out .right (2 + preL.length)
    (by simp [moveHeadNat]; omega) hsp0
  have hs_mid : BlockRunsTo
      (B_ifSym .wall
        (B_step id .right ;; B_moveWhile (· != .blank) .right ;;
          compileInnerList g (body isFirst true (g == .b1)))
        (B_goRightBlankFromIn ;;
          compileInnerList g (body isFirst false (g == .b1))))
      S (2 + preL.length) (listTape (emitCells midM0 out))
      (emitCells midM0 (out ++ ev)).length (listTape (emitCells midM0 (out ++ ev))) := by
    cases sufR with
    | nil =>
        have hcellW : listTape (emitCells midM0 out) (2 + preL.length) = .wall := by
          have heq : emitCells midM0 out =
              ([SM73TapeSym.wall] ++ preL ++ [SM73TapeSym.m0]) ++ [SM73TapeSym.wall] ++
                out.map boolToTapeSym := by simp [emitCells, midM0, List.append_assoc]
          have hlen : ([SM73TapeSym.wall] ++ preL ++ [SM73TapeSym.m0]).length = 2 + preL.length := by
            simp; omega
          rw [heq, ← hlen, listTape_get_sandwich]
        have hm1 := BlockRunsTo.moveId S .right (listTape (emitCells midM0 out))
          (2 + preL.length) (3 + preL.length) (by simp [moveHeadNat]; omega)
          (by simp [emitCells, midOrig] at hsp0; omega) (by simp [emitCells, midOrig] at hsp0; omega)
        have heqB : emitCells midM0 out =
            ([SM73TapeSym.wall] ++ midM0 ++ [SM73TapeSym.wall]) ++ out.map boolToTapeSym := by
          simp [emitCells, List.append_assoc]
        have hm2 := moveWhile_right_to_blank (cond := (· != .blank)) (S := S)
          ([SM73TapeSym.wall] ++ midM0 ++ [SM73TapeSym.wall]) (out.map boolToTapeSym) (by decide)
          (fun a ha => bne_iff_ne.mpr (map_boolToTapeSym_not_special out ha).2.1)
          (by rw [← heqB]; simp [emitCells, midM0, midOrig] at hsp0 ⊢; omega)
        have hlenB : ([SM73TapeSym.wall] ++ midM0 ++ [SM73TapeSym.wall]).length = 3 + preL.length := by
          simp [midM0]; omega
        rw [← heqB, hlenB] at hm2
        have hcil := compileInnerList_runs S g chunks preL [] hpre hsuf
          (body isFirst true (g == .b1)) out hfc hspE
        exact BlockRunsTo.ifSym_eq hcellW (BlockRunsTo.seq hm1 (BlockRunsTo.seq hm2 hcil))
    | cons a sufR' =>
        have hcellNW : listTape (emitCells midM0 out) (2 + preL.length) ≠ .wall := by
          have heq_m0 : midM0 = (preL ++ [SM73TapeSym.m0]) ++ [a] ++ sufR' := by
            simp [midM0, List.append_assoc]
          have hlen : 1 + (preL ++ [SM73TapeSym.m0]).length = 2 + preL.length := by simp; omega
          rw [heq_m0, ← hlen, emitCells_get_mid]; exact (validLeft_not_special hsuf List.mem_cons_self).1
        have hgr := goRightBlankFromIn_runs S (preL ++ [SM73TapeSym.m0]) (a :: sufR') out
          (fun x hx => (validLeft_not_special hsuf hx).1)
          (by simp [emitCells, midOrig] at hsp0 ⊢; omega)
        have heq_m0 : (preL ++ [SM73TapeSym.m0]) ++ (a :: sufR') = midM0 := by
          simp [midM0, List.append_assoc]
        have hlen_p : 1 + (preL ++ [SM73TapeSym.m0]).length = 2 + preL.length := by simp; omega
        rw [heq_m0, hlen_p] at hgr
        have hcil := compileInnerList_runs S g chunks preL (a :: sufR') hpre hsuf
          (body isFirst false (g == .b1)) out hfc hspE
        exact BlockRunsTo.ifSym_ne hcellNW (BlockRunsTo.seq hgr hcil)
  have hs3 := goLeftWall1_runs S midM0 (out ++ ev) hspE
  have hs4 : BlockRunsTo (B_moveWhile (· != .m0) .left) S (1 + midM0.length)
      (listTape (emitCells midM0 (out ++ ev))) (1 + preL.length)
      (listTape (emitCells midM0 (out ++ ev))) := by
    have heq : emitCells midM0 (out ++ ev) =
        ([SM73TapeSym.wall] ++ preL) ++ [SM73TapeSym.m0] ++
          (sufR ++ [SM73TapeSym.wall]) ++ (out ++ ev).map boolToTapeSym := by
      simp [emitCells, midM0, List.append_assoc]
    have hw := moveWhile_left_to_stop (cond := (· != .m0)) (S := S)
      ([SM73TapeSym.wall] ++ preL) .m0 (sufR ++ [SM73TapeSym.wall])
      ((out ++ ev).map boolToTapeSym) (by decide)
      (fun a ha => bne_iff_ne.mpr (by
        rcases List.mem_append.mp ha with hs | hw'
        · exact (validLeft_not_special hsuf hs).2.2.2
        · simp at hw'; subst hw'; decide))
      (by simp [emitCells, midM0] at hspE ⊢; omega)
    have hlen1 : ([SM73TapeSym.wall] ++ preL).length = 1 + preL.length := by simp; omega
    have hlen2 : (1 + preL.length) + (sufR ++ [SM73TapeSym.wall]).length = 1 + midM0.length := by
      simp [midM0]; omega
    rw [← heq, hlen1, hlen2] at hw; exact hw
  have hs5 := emitCells_write_mid S preL .m0 g sufR (out ++ ev) .right
    (1 + (preL ++ [g]).length) (by simp [moveHeadNat]; omega) hspE
  exact BlockRunsTo.seq hs1 (BlockRunsTo.seq hs_mid (BlockRunsTo.seq hs3 (BlockRunsTo.seq hs4 hs5)))

/-! ### `outerLoopM_runs` and `compileEmitProg_runs` -/
private theorem outerWhile_runs (S : ℕ) (body : Bool → Bool → Bool → List EmitOpInner) (chunks : List (List Bool)) :
    ∀ (curR preL : List SM73TapeSym) (out : List Bool),
      ValidLeft preL → ValidLeft curR →
      (∀ (a b : List SM73TapeSym) (g : SM73TapeSym), preL ++ curR = a ++ [g] ++ b →
        ∀ idx, EmitOpInner.fixedChunk idx ∈ body false b.isEmpty (g == .b1) →
          idx < chunks.length ∧ ValidMidM0 (a ++ [SM73TapeSym.m0] ++ b) ∧
          ∃ restSym, (a ++ [SM73TapeSym.m0] ++ b).map (unmaskSym g) =
            ((chunks.take (idx + 1)).flatMap encChunk).map boolToTapeSym ++ restSym) →
      (emitCells (preL ++ curR)
        (out ++ ((List.finRange curR.length).map fun j =>
          let i := preL.length + j.val; let m := preL.length + curR.length
          ((body false (i + 1 == m) (curR[j.val] == .b1)).map
            (EmitOpInner.eval chunks m i)).flatten).flatten)).length < S →
      BlockRunsTo (B_while (· != .wall) (B_oneOuterIter false body)) S
        (1 + preL.length) (listTape (emitCells (preL ++ curR) out))
        (1 + (preL ++ curR).length)
        (listTape (emitCells (preL ++ curR)
          (out ++ ((List.finRange curR.length).map fun j =>
            let i := preL.length + j.val; let m := preL.length + curR.length
            ((body false (i + 1 == m) (curR[j.val] == .b1)).map
              (EmitOpInner.eval chunks m i)).flatten).flatten)))
  | [], preL, out, _, _, _, hsp => by
      simp only [List.append_nil, List.length_nil, List.finRange_zero, List.map_nil, List.flatten_nil] at hsp ⊢
      have hcell : listTape (emitCells preL out) (1 + preL.length) = .wall := by
        have heq : emitCells preL out =
            ([SM73TapeSym.wall] ++ preL) ++ [SM73TapeSym.wall] ++ out.map boolToTapeSym := by
          simp [emitCells]
        have hlen : ([SM73TapeSym.wall] ++ preL).length = 1 + preL.length := by simp; omega
        rw [heq, ← hlen, listTape_get_sandwich]
      exact BlockRunsTo.while_false _ (by rw [hcell]; simp) (by simp [emitCells] at hsp; omega)
  | g :: curR, preL, out, hpre, hcur, hfc, hsp => by
      have hg : g = .b0 ∨ g = .b1 ∨ g = .mSep := hcur g List.mem_cons_self
      have hcur' : ValidLeft curR := fun a ha => hcur a (List.mem_cons_of_mem _ ha)
      have heq_m : preL ++ (g :: curR) = preL ++ [g] ++ curR := by simp [List.append_assoc]
      let ev0 := ((body false curR.isEmpty (g == .b1)).map
        (EmitOpInner.eval chunks (preL.length + 1 + curR.length) preL.length)).flatten
      have hfin_split : ((List.finRange (g :: curR).length).map fun j =>
            let i := preL.length + j.val; let m := preL.length + (g :: curR).length
            let xs0 := g :: curR
            ((body false (i + 1 == m) (xs0[j.val] == .b1)).map
              (EmitOpInner.eval chunks m i)).flatten).flatten =
          ev0 ++ ((List.finRange curR.length).map fun j =>
            let i := (preL ++ [g]).length + j.val; let m := (preL ++ [g]).length + curR.length
            ((body false (i + 1 == m) (curR[j.val] == .b1)).map
              (EmitOpInner.eval chunks m i)).flatten).flatten := by
        simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map, List.flatten_cons]; congr 1
        · dsimp only [ev0]
          have hm_len : preL.length + (curR.length + 1) = preL.length + 1 + curR.length := by omega
          have hl_eq : (preL.length + 1 == preL.length + 1 + curR.length) = curR.isEmpty := by
            cases curR <;> simp [BEq.beq]
          simp only [Fin.val_zero, List.getElem_cons_zero, Nat.add_zero, hm_len, hl_eq]
        · congr 1; apply List.map_congr_left; intro j _
          dsimp only [Function.comp_def, Fin.val_succ, List.getElem_cons_succ]
          have h1 : preL.length + (j.val + 1) = preL.length + 1 + j.val := by omega
          have h2 : preL.length + (curR.length + 1) = preL.length + 1 + curR.length := by omega
          have h3 : (preL ++ [g]).length = preL.length + 1 := by simp
          rw [h1, h2, h3]
      rw [hfin_split] at hsp ⊢
      have hcell : listTape (emitCells (preL ++ (g :: curR)) out) (1 + preL.length) = g := by
        rw [heq_m]; exact emitCells_get_mid preL g curR out
      have hc : (listTape (emitCells (preL ++ (g :: curR)) out) (1 + preL.length) != .wall) = true := by
        rw [hcell]; rcases hg with rfl | rfl | rfl <;> decide
      have hsp_ev0 : (emitCells (preL ++ [g] ++ curR) (out ++ ev0)).length < S := by
        rw [← heq_m]
        simp only [emitCells, List.length_append, List.length_cons, List.length_nil, List.length_map] at hsp ⊢; omega
      have hiter := oneOuterIter_runs S false body chunks preL g curR out hpre hg hcur'
        (fun idx hm => hfc preL curR g (by simp [List.append_assoc]) idx hm) hsp_ev0
      rw [← heq_m] at hiter
      have hih := outerWhile_runs S body chunks curR (preL ++ [g]) (out ++ ev0)
        (fun a ha => by rcases List.mem_append.mp ha with h1 | h2
                        · exact hpre a h1
                        · simp at h2; subst h2; exact hg)
        hcur' (fun a b g' hab => hfc a b g' (by simpa [List.append_assoc] using hab))
        (by simpa [List.append_assoc] using hsp)
      have heq_m2 : (preL ++ [g]) ++ curR = preL ++ (g :: curR) := by simp [List.append_assoc]
      rw [heq_m2, List.append_assoc out ev0 _] at hih; exact BlockRunsTo.while_true hc hiter hih
private theorem outerLoopM_runs (S : ℕ) (body : Bool → Bool → Bool → List EmitOpInner)
    (chunks : List (List Bool)) (x : List Bool) (left : List SM73TapeSym) (out : List Bool)
    (hx : 1 ≤ x.length) (hlen : left.length = x.length) (hleft : ValidLeft left)
    (hcompat : (∀ f l, body f l false = body f l true ∧
        ∀ op ∈ body f l false, ∀ idx, op ≠ .fixedChunk idx) ∨
      (left = x.map boolToTapeSym ∧ ∀ f l b idx,
        EmitOpInner.fixedChunk idx ∈ body f l b →
          idx < chunks.length ∧ ∃ restB, x = (chunks.take (idx + 1)).flatMap encChunk ++ restB))
    (hsp : (emitCells left (out ++ (EmitProg.loopM body).eval chunks x)).length < S) :
    BlockRunsTo (B_outerLoopM body) S (emitCells left out).length (listTape (emitCells left out))
      (emitCells left (out ++ (EmitProg.loopM body).eval chunks x)).length
      (listTape (emitCells left (out ++ (EmitProg.loopM body).eval chunks x))) := by
  have heval_eq : (EmitProg.loopM body).eval chunks x =
      ((List.finRange left.length).map fun i =>
        ((body (i.val == 0) (i.val + 1 == left.length) (left[i.val] == .b1)).map
          (EmitOpInner.eval chunks left.length i.val)).flatten).flatten := by
    dsimp only [EmitProg.eval]
    have hmap_len : ∀ (M : ℕ) (hM : M = x.length) (hlf : ∀ k (hk : k < M),
        body (k == 0) (k + 1 == M) (left[k]'(by omega) == .b1) =
          body (k == 0) (k + 1 == x.length) (x[k]'(by omega))),
        ((List.finRange M).map fun i =>
          ((body (i.val == 0) (i.val + 1 == M) (left[i.val]'(by omega) == .b1)).map
            (EmitOpInner.eval chunks M i.val)).flatten) =
        ((List.finRange x.length).map fun i =>
          ((body (i.val == 0) (i.val + 1 == x.length) x[i.val]).map
            (EmitOpInner.eval chunks x.length i.val)).flatten) := by
      rintro _ rfl hlf; apply List.map_congr_left; intro i _; rw [hlf i.val i.isLt]
    congr 1; symm; refine hmap_len left.length hlen fun k hk => ?_
    have hk_eq : (k + 1 == left.length) = (k + 1 == x.length) := by rw [hlen]
    rw [hk_eq]
    rcases hcompat with hpure | ⟨hlx, _⟩
    · cases (left[k] == .b1) <;> cases x[k] <;> simp [(hpure _ _).1]
    · have hlk : (left[k] == .b1) = x[k] := by
        subst hlx; simp only [List.getElem_map]; cases x[k] <;> rfl
      rw [hlk]
  have hfc_all : ∀ (isF : Bool) (a b : List SM73TapeSym) (g : SM73TapeSym),
      left = a ++ [g] ++ b →
      ∀ idx, EmitOpInner.fixedChunk idx ∈ body isF b.isEmpty (g == .b1) →
        idx < chunks.length ∧ ValidMidM0 (a ++ [SM73TapeSym.m0] ++ b) ∧
        ∃ restSym, (a ++ [SM73TapeSym.m0] ++ b).map (unmaskSym g) =
          ((chunks.take (idx + 1)).flatMap encChunk).map boolToTapeSym ++ restSym := by
    intro isF a b g hsplit idx hmem
    rcases hcompat with hpure | ⟨hlx, hfc_x⟩
    · exfalso
      have hmemF : EmitOpInner.fixedChunk idx ∈ body isF b.isEmpty false := by
        cases hb : (g == .b1)
        · rw [hb] at hmem; exact hmem
        · rw [hb, ← (hpure _ _).1] at hmem; exact hmem
      exact (hpure _ _).2 _ hmemF idx rfl
    · obtain ⟨hidx, restB, hx_eq⟩ := hfc_x isF b.isEmpty (g == .b1) idx hmem
      have hl_bits : ∀ c ∈ left, c = .b0 ∨ c = .b1 := by
        subst hlx; intro c hc; rcases List.mem_map.mp hc with ⟨bit, _, rfl⟩
        exact boolToTapeSym_bits bit
      have hmv : ValidMidM0 (a ++ [SM73TapeSym.m0] ++ b) := by
        intro c hc; simp only [List.mem_append, List.mem_singleton] at hc
        rcases hc with (ha | rfl) | hb
        · rcases hl_bits c (by rw [hsplit]; simp [ha]) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr rfl)
        · rcases hl_bits c (by rw [hsplit]; simp [hb]) with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
      have hunmask_id : ∀ (u : List SM73TapeSym), (∀ c ∈ u, c = .b0 ∨ c = .b1) →
          u.map (unmaskSym g) = u := by
        intro u hu; induction u with
        | nil => rfl
        | cons c u ihu =>
          have hc_b := hu c List.mem_cons_self
          have hc_u : unmaskSym g c = c := by rcases hc_b with rfl | rfl <;> rfl
          simp [hc_u, ihu (fun d hd => hu d (List.mem_cons_of_mem _ hd))]
      have hmap_eq : (a ++ [SM73TapeSym.m0] ++ b).map (unmaskSym g) = left := by
        rw [List.map_append, List.map_append, List.map_singleton]; have hm0 : unmaskSym g .m0 = g := rfl
        rw [hm0, hunmask_id a (fun c hc => hl_bits c (by rw [hsplit]; simp [hc])),
          hunmask_id b (fun c hc => hl_bits c (by rw [hsplit]; simp [hc])), ← hsplit]
      refine ⟨hidx, hmv, restB.map boolToTapeSym, ?_⟩; rw [hmap_eq, hlx, hx_eq, List.map_append]
  rw [heval_eq] at hsp ⊢
  cases left with
  | nil => simp at hlen; omega
  | cons g0 restL =>
      have hg0 : g0 = .b0 ∨ g0 = .b1 ∨ g0 = .mSep := hleft g0 List.mem_cons_self
      have hrestL : ValidLeft restL := fun a ha => hleft a (List.mem_cons_of_mem _ ha)
      let evFirst := ((body true restL.isEmpty (g0 == .b1)).map
        (EmitOpInner.eval chunks (0 + 1 + restL.length) 0)).flatten
      have hfin_split : ((List.finRange (g0 :: restL).length).map fun i =>
            let xs0 := g0 :: restL
            ((body (i.val == 0) (i.val + 1 == xs0.length) (xs0[i.val] == .b1)).map
              (EmitOpInner.eval chunks xs0.length i.val)).flatten).flatten =
          evFirst ++ ((List.finRange restL.length).map fun j =>
            let i := 1 + j.val; let m := 1 + restL.length
            ((body false (i + 1 == m) (restL[j.val] == .b1)).map
              (EmitOpInner.eval chunks m i)).flatten).flatten := by
        simp only [List.length_cons, List.finRange_succ, List.map_cons, List.map_map, List.flatten_cons]; congr 1
        · dsimp only [evFirst]
          have hm_len : restL.length + 1 = 0 + 1 + restL.length := by omega
          have hl_eq : (0 + 1 == 0 + 1 + restL.length) = restL.isEmpty := by
            cases restL <;> simp [BEq.beq]
          simp only [Fin.val_zero, BEq.rfl, List.getElem_cons_zero, hm_len, hl_eq]
        · congr 1; apply List.map_congr_left; intro j _
          dsimp only [Function.comp_def, Fin.val_succ, List.getElem_cons_succ]
          have h1 : (j.val + 1 == 0) = false := by simp [BEq.beq]
          have h2 : j.val + 1 = 1 + j.val := by omega
          have h3 : restL.length + 1 = 1 + restL.length := by omega
          rw [h1, h2, h3]
      rw [hfin_split] at hsp ⊢
      have hsp0 : (emitCells (g0 :: restL) out).length < S := by
        simp only [emitCells, List.length_append, List.length_cons, List.length_nil, List.length_map] at hsp ⊢; omega
      have h1 := goLeftWall0_runs S (g0 :: restL) out
        (fun a ha => (validLeft_not_special hleft ha).1) hsp0
      have h2 := BlockRunsTo.moveId S .right (listTape (emitCells (g0 :: restL) out)) 0 1 rfl
        (by simp [emitCells] at hsp0; omega) (by simp [emitCells] at hsp0; omega)
      have hsp_evF : (emitCells ([] ++ [g0] ++ restL) (out ++ evFirst)).length < S := by
        simp only [emitCells, List.nil_append, List.cons_append, List.length_append,
          List.length_cons, List.length_nil, List.length_map] at hsp ⊢
        omega
      have h3 := oneOuterIter_runs S true body chunks [] g0 restL out
        (fun _ h => nomatch h) hg0 hrestL
        (fun idx hm => hfc_all true [] restL g0 rfl idx hm) hsp_evF
      simp only [List.nil_append, List.cons_append, List.length_cons, List.length_nil, Nat.zero_add] at h3
      have h4 := outerWhile_runs S body chunks restL [g0] (out ++ evFirst)
        (fun a ha => by simp at ha; subst ha; exact hg0) hrestL
        (fun a b g' hab => hfc_all false a b g' hab)
        (by simpa [List.append_assoc] using hsp)
      simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, Nat.zero_add] at h4
      rw [List.append_assoc out evFirst _] at h4
      let outFinal := out ++ (evFirst ++ ((List.finRange restL.length).map fun j =>
        let i := 1 + j.val; let m := 1 + restL.length
        ((body false (i + 1 == m) (restL[j.val] == .b1)).map
          (EmitOpInner.eval chunks m i)).flatten).flatten)
      have h5 := BlockRunsTo.moveId S .right (listTape (emitCells (g0 :: restL) outFinal))
        (1 + (g0 :: restL).length) (2 + (g0 :: restL).length)
        (by simp [moveHeadNat]; omega)
        (by simp only [emitCells, List.length_append, List.length_cons,
              List.length_nil, List.length_map] at hsp ⊢; omega)
        (by simp only [emitCells, List.length_append, List.length_cons,
              List.length_nil, List.length_map] at hsp ⊢; omega)
      have heq6 : emitCells (g0 :: restL) outFinal =
          ([SM73TapeSym.wall] ++ (g0 :: restL) ++ [SM73TapeSym.wall]) ++
            outFinal.map boolToTapeSym := by simp [emitCells, List.append_assoc]
      have h6 := moveWhile_right_to_blank (cond := (· != .blank)) (S := S)
        ([SM73TapeSym.wall] ++ (g0 :: restL) ++ [SM73TapeSym.wall])
        (outFinal.map boolToTapeSym) (by decide)
        (fun a ha => bne_iff_ne.mpr (map_boolToTapeSym_not_special outFinal ha).2.1)
        (by rw [← heq6]; exact hsp)
      have hlen6 : ([SM73TapeSym.wall] ++ (g0 :: restL) ++ [SM73TapeSym.wall]).length =
          2 + (g0 :: restL).length := by simp; omega
      rw [← heq6, hlen6] at h6
      exact BlockRunsTo.seq h1 (BlockRunsTo.seq h2 (BlockRunsTo.seq h3
        (BlockRunsTo.seq h4 (BlockRunsTo.seq h5 h6))))
/-- Compatibility of tape prefix `left` with all chunk/input-bit accesses in `p : EmitProg`. -/
def CompatibleLeft (chunks : List (List Bool)) (x : List Bool) (left : List SM73TapeSym) : EmitProg → Prop
  | .nop | .lit _ | .repeatAll _ => True
  | .seq p₁ p₂ => CompatibleLeft chunks x left p₁ ∧ CompatibleLeft chunks x left p₂
  | .fixedChunk idx =>
      idx < chunks.length ∧ ValidMidM0 left ∧
      ∃ restSym, left.map (unmaskSym .b0) =
        ((chunks.take (idx + 1)).flatMap encChunk).map boolToTapeSym ++ restSym
  | .loopM body =>
      (∀ f l, body f l false = body f l true ∧
        ∀ op ∈ body f l false, ∀ idx, op ≠ .fixedChunk idx) ∨
      (left = x.map boolToTapeSym ∧ ∀ f l b idx,
        EmitOpInner.fixedChunk idx ∈ body f l b →
          idx < chunks.length ∧ ∃ restB, x = (chunks.take (idx + 1)).flatMap encChunk ++ restB)
private theorem pureCount_compatibleLeft (chunks : List (List Bool)) (x : List Bool) (left : List SM73TapeSym) :
    ∀ {p : EmitProg}, p.PureCount → CompatibleLeft chunks x left p
  | .nop, _ | .lit _, _ | .repeatAll _, _ => trivial
  | .fixedChunk _, h => nomatch h
  | .seq _ _, ⟨h1, h2⟩ => ⟨pureCount_compatibleLeft chunks x left h1,
      pureCount_compatibleLeft chunks x left h2⟩
  | .loopM _, h => Or.inl h
private theorem compileEmitProg_runs (S : ℕ) (chunks : List (List Bool)) (x : List Bool)
    (left : List SM73TapeSym) (hx : 1 ≤ x.length) (hlen : left.length = x.length)
    (hleft : ValidLeft left) :
    ∀ (p : EmitProg) (out : List Bool),
      CompatibleLeft chunks x left p →
      (emitCells left (out ++ p.eval chunks x)).length < S →
      BlockRunsTo (compileEmitProg p) S (emitCells left out).length (listTape (emitCells left out))
        (emitCells left (out ++ p.eval chunks x)).length
        (listTape (emitCells left (out ++ p.eval chunks x)))
  | .nop, out, _, hsp => by
      simp only [EmitProg.eval, List.append_nil] at hsp ⊢; exact BlockRunsTo.nop _ hsp
  | .lit bs, out, _, hsp => appendBits_runs S left bs out hsp
  | .repeatAll bs, out, _, hsp => by
      dsimp only [compileEmitProg, EmitProg.eval] at hsp ⊢; rw [← hlen] at hsp ⊢
      exact repeatAll_runs S left out bs hleft hsp
  | .fixedChunk idx, out, ⟨hidx, hmv, restSym, hmap⟩, hsp =>
      copyFixedChunk_runs S .b0 idx chunks left restSym out hidx hmv hmap hsp
  | .seq p₁ p₂, out, ⟨hc1, hc2⟩, hsp => by
      dsimp only [compileEmitProg, EmitProg.eval] at hsp ⊢
      have h1 := compileEmitProg_runs S chunks x left hx hlen hleft p₁ out hc1
        (by simp [emitCells] at hsp ⊢; omega)
      have h2 := compileEmitProg_runs S chunks x left hx hlen hleft p₂
        (out ++ p₁.eval chunks x) hc2 (by simpa [List.append_assoc] using hsp)
      rw [List.append_assoc] at h2; exact BlockRunsTo.seq h1 h2
  | .loopM body, out, hc, hsp =>
      outerLoopM_runs S body chunks x left out hx hlen hleft hc hsp

/-! ### `MaxChunkLt`, `B_interleaveFrom8`, `B_shiftLeftToZero`, and Flagship Theorem 1 -/
/-- Upper bound `N` on all `.fixedChunk idx` indices occurring in `p : EmitProg`. -/
def _root_.PNP.SM73NonElementaryLowerBoundTheorem.EmitProg.MaxChunkLt (N : ℕ) : EmitProg → Prop
  | .nop | .lit _ | .repeatAll _ => True
  | .seq p₁ p₂ => p₁.MaxChunkLt N ∧ p₂.MaxChunkLt N
  | .fixedChunk idx => idx < N
  | .loopM body => ∀ f l b idx, EmitOpInner.fixedChunk idx ∈ body f l b → idx < N
@[simp] private theorem maxChunkLt_epConst (N K : ℕ) (e : SFRegex (SM73Alpha K)) :
    (epConst K e).MaxChunkLt N := trivial
@[simp] private theorem maxChunkLt_epPowM (N K : ℕ) (r : SFRegex (SM73Alpha K)) :
    (epPowM K r).MaxChunkLt N := ⟨trivial, trivial⟩
@[simp] private theorem maxChunkLt_epCompl (N K : ℕ) (p : EmitProg) :
    (epCompl K p).MaxChunkLt N ↔ p.MaxChunkLt N := by
  simp [epCompl, EmitProg.MaxChunkLt]
@[simp] private theorem maxChunkLt_epUnion (N : ℕ) (a b : EmitProg) :
    (epUnion a b).MaxChunkLt N ↔ a.MaxChunkLt N ∧ b.MaxChunkLt N := by
  simp [epUnion, EmitProg.MaxChunkLt]
@[simp] private theorem maxChunkLt_epConcat (N : ℕ) (a b : EmitProg) :
    (epConcat a b).MaxChunkLt N ↔ a.MaxChunkLt N ∧ b.MaxChunkLt N := by
  simp [epConcat, EmitProg.MaxChunkLt]
@[simp] private theorem maxChunkLt_epInter (N K : ℕ) (a b : EmitProg) :
    (epInter K a b).MaxChunkLt N ↔ a.MaxChunkLt N ∧ b.MaxChunkLt N := by
  simp [epInter]
private theorem pureCount_maxChunkLt (N : ℕ) : ∀ {p : EmitProg}, p.PureCount → p.MaxChunkLt N
  | .nop, _ | .lit _, _ | .repeatAll _, _ => trivial
  | .fixedChunk _, h => nomatch h
  | .seq _ _, ⟨h1, h2⟩ => ⟨pureCount_maxChunkLt N h1, pureCount_maxChunkLt N h2⟩
  | .loopM _, h => fun f l b idx hmem => by
      cases hb : b
      · rw [hb] at hmem; exact absurd rfl ((h f l).2 _ hmem idx)
      · rw [hb, ← (h f l).1] at hmem; exact absurd rfl ((h f l).2 _ hmem idx)
private theorem maxChunkLt_mono {N₁ N₂ : ℕ} (hle : N₁ ≤ N₂) : ∀ {p : EmitProg}, p.MaxChunkLt N₁ → p.MaxChunkLt N₂
  | .nop, _ | .lit _, _ | .repeatAll _, _ => trivial
  | .fixedChunk _, h => lt_of_lt_of_le h hle
  | .seq _ _, ⟨h1, h2⟩ => ⟨maxChunkLt_mono hle h1, maxChunkLt_mono hle h2⟩
  | .loopM _, h => fun f l b idx hm => lt_of_lt_of_le (h f l b idx hm) hle
private theorem maxChunkLt_compatibleLeft (chunks : List (List Bool)) (tail : List Bool) :
    ∀ {p : EmitProg}, p.MaxChunkLt chunks.length →
      CompatibleLeft chunks (chunks.flatMap encChunk ++ tail)
        ((chunks.flatMap encChunk ++ tail).map boolToTapeSym) p
  | .nop, _ | .lit _, _ | .repeatAll _, _ => trivial
  | .seq _ _, ⟨h1, h2⟩ => ⟨maxChunkLt_compatibleLeft chunks tail h1,
      maxChunkLt_compatibleLeft chunks tail h2⟩
  | .fixedChunk idx, hidx => by
      let x := chunks.flatMap encChunk ++ tail
      have hmv : ValidMidM0 (x.map boolToTapeSym) := fun a ha => by
        rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
        rcases boolToTapeSym_bits b with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
      have hunmask : (x.map boolToTapeSym).map (unmaskSym .b0) = x.map boolToTapeSym := by
        rw [List.map_map]; apply List.map_congr_left; intro b _; cases b <;> rfl
      have hsplit : chunks = chunks.take (idx + 1) ++ chunks.drop (idx + 1) :=
        (List.take_append_drop (idx + 1) chunks).symm
      refine ⟨hidx, hmv, (((chunks.drop (idx + 1)).flatMap encChunk ++ tail).map boolToTapeSym), ?_⟩
      rw [hunmask, ← List.map_append]; congr 1; dsimp only [x]
      conv_lhs => rw [hsplit, List.flatMap_append]
      simp [List.append_assoc]
  | .loopM _, h => Or.inr ⟨rfl, fun f l b idx hm => by
      have hidx := h f l b idx hm
      have hsplit : chunks = chunks.take (idx + 1) ++ chunks.drop (idx + 1) :=
        (List.take_append_drop (idx + 1) chunks).symm
      refine ⟨hidx, (chunks.drop (idx + 1)).flatMap encChunk ++ tail, ?_⟩
      conv_lhs => rw [hsplit, List.flatMap_append]
      simp [List.append_assoc]⟩
private theorem emitBfInc2Prog_maxChunkLt (N K : ℕ) :
    ∀ (k' : ℕ) (hk : k' + 1 < K), (emitBfInc2Prog K k' hk).MaxChunkLt N
  | 0, hk => by
      intro f l b idx hm
      have hno : ∀ c d, EmitOpInner.fixedChunk idx ∉ bfIncZeroTermOps K hk c d := fun c d => by
        simp [bfIncZeroTermOps, inConcat, inConst, inPowBefore, inPowAfter]
      simp only [List.mem_append, List.mem_singleton] at hm
      rcases hm with ((((((h | h) | h) | h) | h) | h) | h) | h
      · exact nomatch h
      · exact absurd h (hno false false)
      · exact nomatch h
      · exact absurd h (hno false true)
      · exact nomatch h
      · exact absurd h (hno true false)
      · cases l <;> simp at h
      · exact absurd h (hno true true)
  | k'' + 1, hk => by
      have hs := pureCount_maxChunkLt N
        (emitSameProg_pureCount K k'' (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt hk)))
      simp [emitBfInc2Prog, hs]
private theorem emitBadFrameClausesProg_maxChunkLt {N : ℕ} (K k' : ℕ) (hk : k' + 1 < K) {pA pP pB pI : EmitProg}
    (hA : pA.MaxChunkLt N) (hP : pP.MaxChunkLt N) (hB : pB.MaxChunkLt N) (hI : pI.MaxChunkLt N) :
    (emitBadFrameClausesProg K k' hk pA pP pB pI).MaxChunkLt N := by
  simp [emitBadFrameClausesProg, epUnionList, hA, hP, hB, hI]
private theorem emitBadFrame2Prog_maxChunkLt (N K : ℕ) :
    ∀ (k : ℕ) (hk : k < K), (emitBadFrame2Prog K k hk).MaxChunkLt N
  | 0, _ => by simp [emitBadFrame2Prog]
  | k' + 1, hk =>
      emitBadFrameClausesProg_maxChunkLt K k' hk
        (by simp [emitBadFrame2Prog_maxChunkLt N K k' (Nat.lt_of_succ_lt hk)])
        trivial trivial (emitBfInc2Prog_maxChunkLt N K k' hk)
private theorem emitPerCellProg_maxChunkLt (k₀ : ℕ) : (emitPerCellProg k₀).MaxChunkLt 8 := by
  intro f l b idx hm; dsimp only [emitPerCellProg] at hm
  simp only [inConcat, inConst, inPowBefore, List.mem_append, List.mem_cons,
    List.not_mem_nil, or_false, false_or, EmitOpInner.fixedChunk.injEq, reduceCtorEq] at hm
  subst hm; cases f <;> cases b <;> decide
private theorem emitPreCompProg_maxChunkLt (k₀ : ℕ) : (emitPreCompProg k₀).MaxChunkLt 8 := by
  have hbf : (emitBadFrameClausesProg (k₀ + 1 + 3) (k₀ + 1) (by omega)
      (epCompl (k₀ + 1 + 3) (emitBadFrame2Prog (k₀ + 1 + 3) (k₀ + 1) (by omega)))
      (.fixedChunk 0) (.fixedChunk 1)
      (emitBfInc2Prog (k₀ + 1 + 3) (k₀ + 1) (by omega))).MaxChunkLt 8 :=
    emitBadFrameClausesProg_maxChunkLt (k₀ + 1 + 3) (k₀ + 1) (by omega)
      (by simp [emitBadFrame2Prog_maxChunkLt 8 (k₀ + 1 + 3) (k₀ + 1) (by omega)])
      (by change 0 < 8; decide) (by change 1 < 8; decide)
      (emitBfInc2Prog_maxChunkLt 8 (k₀ + 1 + 3) (k₀ + 1) (by omega))
  have hpc := emitPerCellProg_maxChunkLt k₀; dsimp only [emitPreCompProg]
  refine ⟨trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, ?_,
    ⟨trivial, by change 2 < 8; decide⟩, ?_, hpc⟩
  · simp [EmitProg.MaxChunkLt, hbf]
  · refine ⟨trivial, ?_⟩; simp [EmitProg.MaxChunkLt]

/-! ### `B_consumeOneChunk` and `B_interleaveFrom8` -/
private def B_consumePairs : TMBlock := B_while (· == .b1)
    (B_writeMove .mSep .right ;;
      B_ifSym .b1
        (B_writeMove .mSep .stay ;; B_emitAndRestore .mSep true)
        (B_writeMove .mSep .stay ;; B_emitAndRestore .mSep false))
private def B_consumeOneChunk : TMBlock := B_writeMove .mSep .right ;; B_consumePairs ;; B_writeMove .mSep .right
private theorem consumePairs_runs (S : ℕ) :
    ∀ (c : List Bool) (midPre midEndRest : List SM73TapeSym) (out : List Bool),
      (∀ a ∈ midEndRest, a ≠ .wall ∧ a ≠ .sep) →
      (∃ midRest, midEndRest = .b0 :: midRest) →
      (emitCells (midPre ++ ((c.flatMap fun b => [true, b]).map boolToTapeSym) ++ midEndRest)
        (out ++ c)).length < S →
      BlockRunsTo B_consumePairs S (1 + midPre.length)
        (listTape (emitCells
          (midPre ++ ((c.flatMap fun b => [true, b]).map boolToTapeSym) ++ midEndRest) out))
        (1 + midPre.length + 2 * c.length)
        (listTape (emitCells
          (midPre ++ List.replicate (2 * c.length) SM73TapeSym.mSep ++ midEndRest) (out ++ c)))
  | [], midPre, _, out, _, ⟨midRest, rfl⟩, hsp => by
      simp only [List.flatMap_nil, List.map_nil, List.append_nil, List.length_nil,
        Nat.mul_zero, Nat.add_zero, List.replicate_zero] at hsp ⊢
      have hcell : listTape (emitCells (midPre ++ (.b0 :: midRest)) out) (1 + midPre.length) = .b0 := by
        simpa [List.append_assoc] using emitCells_get_mid midPre .b0 midRest out
      exact BlockRunsTo.while_false _ (by rw [hcell]; decide) (by simp [emitCells] at hsp; omega)
  | b :: c, midPre, midEndRest, out, hns, hend, hsp => by
      let restPairs := (c.flatMap fun x => [true, x]).map boolToTapeSym
      have hns_rest : ∀ a ∈ restPairs ++ midEndRest, a ≠ .wall ∧ a ≠ .sep := fun a ha => by
        rcases List.mem_append.mp ha with hp | he
        · have hv := map_boolToTapeSym_not_special _ hp; exact ⟨hv.1, hv.2.2.1⟩
        · exact hns a he
      have hmap_cons : ((b :: c).flatMap fun x => [true, x]).map boolToTapeSym =
          [SM73TapeSym.b1, boolToTapeSym b] ++ restPairs := by
        simp [restPairs, boolToTapeSym]
      rw [hmap_cons] at hsp ⊢; let mid0 := midPre ++ ([SM73TapeSym.b1, boolToTapeSym b] ++ restPairs) ++ midEndRest
      let mid1 := (midPre ++ [SM73TapeSym.mSep]) ++ [boolToTapeSym b] ++ (restPairs ++ midEndRest)
      let mid2 := (midPre ++ [SM73TapeSym.mSep]) ++ [SM73TapeSym.mSep] ++ (restPairs ++ midEndRest)
      have hsp0 : (emitCells mid0 out).length < S := by
        simp only [emitCells, mid0, List.length_append, List.length_cons, List.length_nil,
          List.length_map] at hsp ⊢; omega
      have hspB : (emitCells mid2 (out ++ [b])).length < S := by
        simp only [emitCells, mid2, List.length_append, List.length_cons, List.length_nil,
          List.length_map] at hsp ⊢; omega
      have hcell0 : listTape (emitCells mid0 out) (1 + midPre.length) = .b1 := by
        simpa [mid0, List.append_assoc] using
          emitCells_get_mid midPre .b1 (boolToTapeSym b :: restPairs ++ midEndRest) out
      have hc : (listTape (emitCells mid0 out) (1 + midPre.length) == .b1) = true := by
        rw [hcell0]; rfl
      have hw1 : BlockRunsTo (B_writeMove .mSep .right) S (1 + midPre.length)
          (listTape (emitCells mid0 out)) (1 + (midPre ++ [SM73TapeSym.mSep]).length)
          (listTape (emitCells mid1 out)) := by
        have hs := emitCells_write_mid S midPre .b1 .mSep
          (boolToTapeSym b :: restPairs ++ midEndRest) out .right
          (1 + (midPre ++ [SM73TapeSym.mSep]).length) (by simp [moveHeadNat]; omega)
          (by simpa [mid0, List.append_assoc] using hsp0)
        simpa [mid0, mid1, List.append_assoc] using hs
      have hcell1 : listTape (emitCells mid1 out) (1 + (midPre ++ [SM73TapeSym.mSep]).length) =
          boolToTapeSym b :=
        emitCells_get_mid (midPre ++ [SM73TapeSym.mSep]) (boolToTapeSym b)
          (restPairs ++ midEndRest) out
      have hw2 := emitCells_write_mid S (midPre ++ [SM73TapeSym.mSep]) (boolToTapeSym b) .mSep
        (restPairs ++ midEndRest) out .stay (1 + (midPre ++ [SM73TapeSym.mSep]).length) rfl
        (by simp only [emitCells, mid0, List.length_append, List.length_cons,
              List.length_nil, List.length_map] at hsp0 ⊢; omega)
      have her := emitAndRestore_runs S .mSep b (midPre ++ [SM73TapeSym.mSep])
        (restPairs ++ midEndRest) out ⟨by decide, by decide⟩ hns_rest hspB
      have hbr : BlockRunsTo
          (B_ifSym .b1
            (B_writeMove .mSep .stay ;; B_emitAndRestore .mSep true)
            (B_writeMove .mSep .stay ;; B_emitAndRestore .mSep false))
          S (1 + (midPre ++ [SM73TapeSym.mSep]).length) (listTape (emitCells mid1 out))
          (1 + (midPre ++ [SM73TapeSym.mSep, SM73TapeSym.mSep]).length)
          (listTape (emitCells mid2 (out ++ [b]))) := by
        have hlen2 : 1 + ((midPre ++ [SM73TapeSym.mSep]) ++ [SM73TapeSym.mSep]).length =
            1 + (midPre ++ [SM73TapeSym.mSep, SM73TapeSym.mSep]).length := by simp
        rw [hlen2] at her; cases b
        · exact BlockRunsTo.ifSym_ne (by rw [hcell1]; decide) (BlockRunsTo.seq hw2 her)
        · exact BlockRunsTo.ifSym_eq hcell1 (BlockRunsTo.seq hw2 her)
      have hrl : restPairs.length = (c.flatMap fun b => [true, b]).length := List.length_map _
      have hih := consumePairs_runs S c (midPre ++ [SM73TapeSym.mSep, SM73TapeSym.mSep])
        midEndRest (out ++ [b]) hns hend
        (by simp only [emitCells, List.length_append, List.length_cons, List.length_nil,
              List.length_map, hrl] at hsp ⊢; omega)
      have heq_in : emitCells ((midPre ++ [SM73TapeSym.mSep, SM73TapeSym.mSep]) ++
          restPairs ++ midEndRest) (out ++ [b]) = emitCells mid2 (out ++ [b]) := by
        simp [mid2, restPairs, List.append_assoc]
      have hlen_end : 1 + (midPre ++ [SM73TapeSym.mSep, SM73TapeSym.mSep]).length + 2 * c.length =
          1 + midPre.length + 2 * (b :: c).length := by simp; omega
      have hrep_eq : (midPre ++ [SM73TapeSym.mSep, SM73TapeSym.mSep]) ++
          List.replicate (2 * c.length) SM73TapeSym.mSep ++ midEndRest =
          midPre ++ List.replicate (2 * (b :: c).length) SM73TapeSym.mSep ++ midEndRest := by
        have hmul : 2 * (b :: c).length = 2 + 2 * c.length := by simp; omega
        rw [hmul, List.replicate_add]; simp [List.replicate, List.append_assoc]
      rw [heq_in, hlen_end, hrep_eq, List.append_assoc out [b] c] at hih
      exact BlockRunsTo.while_true hc (BlockRunsTo.seq hw1 hbr) hih
private theorem encChunk_length (c : List Bool) : (encChunk c).length = 2 * c.length + 2 := by
  have hfl : (c.flatMap fun b => [true, b]).length = 2 * c.length := by
    induction c with
    | nil => rfl
    | cons _ _ ih => simp only [List.flatMap_cons, List.cons_append, List.nil_append,
        List.length_cons, ih]; omega
  simp only [encChunk, List.cons_append, List.length_cons, List.length_append, List.length_nil, hfl]
private theorem consumeOneChunk_runs (S : ℕ) (c : List Bool) (midPre midRest : List SM73TapeSym) (out : List Bool)
    (hns : ∀ a ∈ midRest, a ≠ .wall ∧ a ≠ .sep)
    (hsp : (emitCells (midPre ++ (encChunk c).map boolToTapeSym ++ midRest) (out ++ c)).length < S) :
    BlockRunsTo B_consumeOneChunk S (1 + midPre.length)
      (listTape (emitCells (midPre ++ (encChunk c).map boolToTapeSym ++ midRest) out))
      (1 + midPre.length + (encChunk c).length)
      (listTape (emitCells (midPre ++ List.replicate (encChunk c).length SM73TapeSym.mSep ++ midRest)
        (out ++ c))) := by
  let pairs := (c.flatMap fun b => [true, b]).map boolToTapeSym
  have hpairs_len : pairs.length = 2 * c.length := by
    have := encChunk_length c
    simp only [encChunk, pairs, List.cons_append, List.length_cons, List.length_append,
      List.length_nil, List.length_map] at this ⊢
    omega
  have henc_map : (encChunk c).map boolToTapeSym = [SM73TapeSym.b1] ++ pairs ++ [SM73TapeSym.b0] := by
    simp [encChunk, pairs, boolToTapeSym]
  have henc_len : (encChunk c).length = 2 * c.length + 2 := encChunk_length c; rw [henc_map] at hsp ⊢
  have hsp0 : (emitCells (midPre ++ ([SM73TapeSym.b1] ++ pairs ++ [SM73TapeSym.b0]) ++ midRest) out).length < S := by
    simp only [emitCells, List.length_append, List.length_cons, List.length_nil, List.length_map] at hsp ⊢; omega
  have hw_open : BlockRunsTo (B_writeMove .mSep .right) S (1 + midPre.length)
      (listTape (emitCells (midPre ++ ([SM73TapeSym.b1] ++ pairs ++ [SM73TapeSym.b0]) ++ midRest) out))
      (1 + (midPre ++ [SM73TapeSym.mSep]).length)
      (listTape (emitCells ((midPre ++ [SM73TapeSym.mSep]) ++ pairs ++ (SM73TapeSym.b0 :: midRest)) out)) := by
    have hs := emitCells_write_mid S midPre .b1 .mSep (pairs ++ (SM73TapeSym.b0 :: midRest)) out .right
      (1 + (midPre ++ [SM73TapeSym.mSep]).length) (by simp [moveHeadNat]; omega)
      (by simpa [List.append_assoc] using hsp0)
    simpa [List.append_assoc] using hs
  have hsp_cp : (emitCells ((midPre ++ [SM73TapeSym.mSep]) ++ pairs ++ (SM73TapeSym.b0 :: midRest))
      (out ++ c)).length < S := by
    simp only [emitCells, List.length_append, List.length_cons, List.length_nil, List.length_map] at hsp ⊢; omega
  have hcp := consumePairs_runs S c (midPre ++ [SM73TapeSym.mSep]) (SM73TapeSym.b0 :: midRest) out
    (fun a ha => by rcases List.mem_cons.mp ha with rfl | hm
                    · exact ⟨by decide, by decide⟩
                    · exact hns a hm)
    ⟨midRest, rfl⟩ hsp_cp
  have hsp_end : (emitCells (((midPre ++ [SM73TapeSym.mSep]) ++
      List.replicate (2 * c.length) SM73TapeSym.mSep) ++ [SM73TapeSym.b0] ++ midRest) (out ++ c)).length < S := by
    simp only [emitCells, List.length_append, List.length_cons, List.length_nil,
      List.length_map, List.length_replicate, hpairs_len] at hsp ⊢; omega
  have hw_close := emitCells_write_mid S
    ((midPre ++ [SM73TapeSym.mSep]) ++ List.replicate (2 * c.length) SM73TapeSym.mSep)
    .b0 .mSep midRest (out ++ c) .right
    (1 + midPre.length + (encChunk c).length)
    (by simp [moveHeadNat, henc_len]; omega) hsp_end
  have heq_close_in : ((midPre ++ [SM73TapeSym.mSep]) ++ List.replicate (2 * c.length) SM73TapeSym.mSep) ++
      [SM73TapeSym.b0] ++ midRest = (midPre ++ [SM73TapeSym.mSep]) ++
      List.replicate (2 * c.length) SM73TapeSym.mSep ++ (SM73TapeSym.b0 :: midRest) := by
    simp [List.append_assoc]
  have hlen_close_in : 1 + (((midPre ++ [SM73TapeSym.mSep]) ++
      List.replicate (2 * c.length) SM73TapeSym.mSep)).length =
      1 + (midPre ++ [SM73TapeSym.mSep]).length + 2 * c.length := by simp; omega
  have heq_close_out : ((midPre ++ [SM73TapeSym.mSep]) ++ List.replicate (2 * c.length) SM73TapeSym.mSep) ++
      [SM73TapeSym.mSep] ++ midRest =
      midPre ++ List.replicate (encChunk c).length SM73TapeSym.mSep ++ midRest := by
    rw [henc_len, show 2 * c.length + 2 = 1 + (2 * c.length + 1) by omega,
      List.replicate_add, List.replicate_add]
    simp [List.replicate, List.append_assoc]
  rw [heq_close_in, hlen_close_in, heq_close_out] at hw_close
  exact BlockRunsTo.seq hw_open (BlockRunsTo.seq hcp hw_close)
private def B_interleaveStep (sameBlock : TMBlock) : TMBlock := B_goRightBlankFromIn ;; sameBlock ;;
  B_goLeftWall0 ;; B_step id .right ;; B_skipChunks .b0 8 ;;
  B_moveWhile (· == .mSep) .right ;; B_consumeOneChunk
private def B_interleaveFrom8 (sameBlock : TMBlock) : TMBlock :=
  B_goLeftWall0 ;; B_step id .right ;; B_skipChunks .b0 8 ;; B_consumeOneChunk ;;
  B_while (· == .b1) (B_interleaveStep sameBlock) ;;
  B_goRightBlankFromIn
private theorem interleaveWhile_runs (S : ℕ) (sameProg : EmitProg) (hsame : sameProg.PureCount)
    (chunks : List (List Bool)) (x : List Bool) (hx : 1 ≤ x.length)
    (pre8Cs : List (List Bool)) (hpre8 : pre8Cs.length = 8)
    (pre8 : List SM73TapeSym) (hpre8_eq : pre8 = (pre8Cs.flatMap encChunk).map boolToTapeSym)
    (endSym : List SM73TapeSym) (hend_bits : ∀ a ∈ endSym, a = .b0 ∨ a = .b1) :
    ∀ (remCs : List (List Bool)) (consumedLen : ℕ) (out : List Bool),
      (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep ++
        (remCs.flatMap encChunk).map boolToTapeSym ++ (SM73TapeSym.b0 :: endSym)).length = x.length →
      (emitCells (pre8 ++ List.replicate (consumedLen + (remCs.flatMap encChunk).length) SM73TapeSym.mSep ++
        (SM73TapeSym.b0 :: endSym))
        (out ++ (remCs.flatMap fun c => sameProg.eval chunks x ++ c))).length < S →
      BlockRunsTo
        (B_while (· == .b1) (B_interleaveStep (compileEmitProg sameProg)))
        S (1 + pre8.length + consumedLen)
        (listTape (emitCells (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep ++
          (remCs.flatMap encChunk).map boolToTapeSym ++ (SM73TapeSym.b0 :: endSym)) out))
        (1 + pre8.length + (consumedLen + (remCs.flatMap encChunk).length))
        (listTape (emitCells
          (pre8 ++ List.replicate (consumedLen + (remCs.flatMap encChunk).length) SM73TapeSym.mSep ++
            (SM73TapeSym.b0 :: endSym))
          (out ++ (remCs.flatMap fun c => sameProg.eval chunks x ++ c))))
  | [], consumedLen, out, _, hsp => by
      simp only [List.flatMap_nil, List.map_nil, List.append_nil, List.length_nil, Nat.add_zero] at hsp ⊢
      have hcell : listTape (emitCells ((pre8 ++ List.replicate consumedLen SM73TapeSym.mSep) ++
          [SM73TapeSym.b0] ++ endSym) out) (1 + (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep).length) = .b0 :=
        emitCells_get_mid (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep) .b0 endSym out
      have hl : 1 + (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep).length =
          1 + pre8.length + consumedLen := by simp; omega
      have he : (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep) ++ [SM73TapeSym.b0] ++ endSym =
          pre8 ++ List.replicate consumedLen SM73TapeSym.mSep ++ (SM73TapeSym.b0 :: endSym) := by
        simp [List.append_assoc]
      rw [hl, he] at hcell
      exact BlockRunsTo.while_false _ (by rw [hcell]; decide)
        (by simp only [emitCells, List.length_append, List.length_cons, List.length_nil,
              List.length_map, List.length_replicate] at hsp ⊢; omega)
  | c :: cs, consumedLen, out, hlen_x, hsp => by
      let sep := sameProg.eval chunks x
      let remSym := ((c :: cs).flatMap encChunk).map boolToTapeSym ++ (SM73TapeSym.b0 :: endSym)
      let curLeft := pre8 ++ List.replicate consumedLen SM73TapeSym.mSep ++ remSym
      have hcur_eq : pre8 ++ List.replicate consumedLen SM73TapeSym.mSep ++
          ((c :: cs).flatMap encChunk).map boolToTapeSym ++ (SM73TapeSym.b0 :: endSym) = curLeft := by
        simp [curLeft, remSym, List.append_assoc]
      rw [hcur_eq] at hlen_x ⊢
      let remTail := ((c.flatMap fun b => [true, b]) ++ [false] ++ cs.flatMap encChunk).map boolToTapeSym ++
        (SM73TapeSym.b0 :: endSym)
      have hrem_head : remSym = SM73TapeSym.b1 :: remTail := by
        simp [remSym, remTail, encChunk, boolToTapeSym, List.append_assoc]
      have hcell : listTape (emitCells curLeft out) (1 + pre8.length + consumedLen) = .b1 := by
        have hl : 1 + (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep).length =
            1 + pre8.length + consumedLen := by simp; omega
        have he : curLeft = (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep) ++
            [SM73TapeSym.b1] ++ remTail := by
          dsimp only [curLeft]; rw [hrem_head]; simp [List.append_assoc]
        rw [he, ← hl]; exact emitCells_get_mid _ .b1 remTail out
      have hc : (listTape (emitCells curLeft out) (1 + pre8.length + consumedLen) == .b1) = true := by
        rw [hcell]; rfl
      have hsp0 : (emitCells curLeft out).length < S := by
        simp only [emitCells, curLeft, remSym, List.flatMap_cons, List.length_append,
          List.length_cons, List.length_nil, List.length_map, List.length_replicate] at hsp ⊢; omega
      have hsp_sep : (emitCells curLeft (out ++ sep)).length < S := by
        simp only [emitCells, curLeft, remSym, sep, List.flatMap_cons, List.length_append,
          List.length_cons, List.length_nil, List.length_map, List.length_replicate] at hsp ⊢; omega
      have hvalid_cur : ValidLeft curLeft := fun a ha => by
        dsimp only [curLeft, remSym] at ha; simp only [List.mem_append, List.mem_replicate, List.mem_cons] at ha
        rcases ha with (hp | ⟨_, rfl⟩) | (hr | (rfl | he))
        · rw [hpre8_eq] at hp
          rcases List.mem_map.mp hp with ⟨b, _, rfl⟩
          rcases boolToTapeSym_bits b with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr rfl)
        · rcases List.mem_map.mp hr with ⟨b, _, rfl⟩
          rcases boolToTapeSym_bits b with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        · exact Or.inl rfl
        · rcases hend_bits a he with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
      have hs1 : BlockRunsTo B_goRightBlankFromIn S (1 + pre8.length + consumedLen)
          (listTape (emitCells curLeft out)) (emitCells curLeft out).length
          (listTape (emitCells curLeft out)) := by
        have hg := goRightBlankFromIn_runs S (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep) remSym out
          (fun a ha => (validLeft_not_special hvalid_cur (by simp [curLeft, ha])).1)
          (by simpa [curLeft, List.append_assoc] using hsp0)
        have hl : 1 + (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep).length =
            1 + pre8.length + consumedLen := by simp; omega
        rw [hl] at hg; simpa [curLeft, List.append_assoc] using hg
      have hs2 := compileEmitProg_runs S chunks x curLeft hx hlen_x hvalid_cur sameProg out
        (pureCount_compatibleLeft chunks x curLeft hsame) hsp_sep
      have hs3 := goLeftWall0_runs S curLeft (out ++ sep)
        (fun a ha => (validLeft_not_special hvalid_cur ha).1) hsp_sep
      have hs4 := BlockRunsTo.moveId S .right (listTape (emitCells curLeft (out ++ sep))) 0 1 rfl
        (by simp [emitCells] at hsp_sep; omega) (by simp [emitCells] at hsp_sep; omega)
      have hmap_pre8 : pre8.map (unmaskSym .b0) = (pre8Cs.flatMap encChunk).map boolToTapeSym := by
        rw [hpre8_eq, List.map_map]; apply List.map_congr_left; intro b _; cases b <;> rfl
      have hs5 := skipChunks_runs S .b0 pre8Cs [] pre8
        (List.replicate consumedLen SM73TapeSym.mSep ++ remSym) (out ++ sep) hmap_pre8
        (by simpa [curLeft, List.append_assoc] using hsp_sep)
      rw [hpre8] at hs5; simp only [List.nil_append] at hs5
      have heq_cur5 : pre8 ++ (List.replicate consumedLen SM73TapeSym.mSep ++ remSym) = curLeft := by
        simp [curLeft, List.append_assoc]
      rw [heq_cur5] at hs5
      have hs6 : BlockRunsTo (B_moveWhile (· == .mSep) .right) S (1 + pre8.length)
          (listTape (emitCells curLeft (out ++ sep))) (1 + pre8.length + consumedLen)
          (listTape (emitCells curLeft (out ++ sep))) := by
        have hw := moveWhile_right_to_stop (cond := (· == .mSep)) (S := S)
          ([SM73TapeSym.wall] ++ pre8) (List.replicate consumedLen SM73TapeSym.mSep) .b1
          (remTail ++ [SM73TapeSym.wall] ++ (out ++ sep).map boolToTapeSym)
          (by decide) (fun a ha => by rw [List.eq_of_mem_replicate ha]; rfl)
          (by simp only [emitCells, curLeft, remSym, List.length_append, List.length_cons,
                List.length_nil, List.length_replicate] at hsp_sep ⊢; omega)
        have heq_e : ([SM73TapeSym.wall] ++ pre8) ++ List.replicate consumedLen SM73TapeSym.mSep ++ [.b1] ++
            (remTail ++ [SM73TapeSym.wall] ++ (out ++ sep).map boolToTapeSym) =
            emitCells curLeft (out ++ sep) := by
          simp only [emitCells, curLeft]; rw [hrem_head]; simp [List.append_assoc]
        have hl1 : ([SM73TapeSym.wall] ++ pre8).length = 1 + pre8.length := by simp; omega
        have hl2 : (1 + pre8.length) + (List.replicate consumedLen SM73TapeSym.mSep).length =
            1 + pre8.length + consumedLen := by simp
        rw [heq_e, hl1, hl2] at hw; exact hw
      let restAfterC := (cs.flatMap encChunk).map boolToTapeSym ++ (SM73TapeSym.b0 :: endSym)
      have hns_after : ∀ a ∈ restAfterC, a ≠ .wall ∧ a ≠ .sep := fun a ha => by
        simp only [restAfterC, List.mem_append, List.mem_cons] at ha
        rcases ha with hc' | (rfl | he)
        · have hv := map_boolToTapeSym_not_special _ hc'; exact ⟨hv.1, hv.2.2.1⟩
        · exact ⟨by decide, by decide⟩
        · rcases hend_bits a he with rfl | rfl <;> decide
      have hsp_c : (emitCells ((pre8 ++ List.replicate consumedLen SM73TapeSym.mSep) ++
          (encChunk c).map boolToTapeSym ++ restAfterC) ((out ++ sep) ++ c)).length < S := by
        simp only [emitCells, restAfterC, sep, List.flatMap_cons, List.length_append,
          List.length_cons, List.length_nil, List.length_map, List.length_replicate] at hsp ⊢; omega
      have hs7 := consumeOneChunk_runs S c (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep)
        restAfterC (out ++ sep) hns_after hsp_c
      have heq_in7 : (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep) ++
          (encChunk c).map boolToTapeSym ++ restAfterC = curLeft := by
        simp [curLeft, remSym, restAfterC, List.flatMap_cons, List.map_append, List.append_assoc]
      have hl_in7 : 1 + (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep).length =
          1 + pre8.length + consumedLen := by simp; omega
      have hl_out7 : 1 + pre8.length + consumedLen + (encChunk c).length =
          1 + pre8.length + (consumedLen + (encChunk c).length) := by omega
      have heq_out7 : (pre8 ++ List.replicate consumedLen SM73TapeSym.mSep) ++
          List.replicate (encChunk c).length SM73TapeSym.mSep ++ restAfterC =
          pre8 ++ List.replicate (consumedLen + (encChunk c).length) SM73TapeSym.mSep ++ restAfterC := by
        rw [List.replicate_add]; simp [List.append_assoc]
      rw [heq_in7, hl_in7, hl_out7, heq_out7] at hs7
      have hlen_next : (pre8 ++ List.replicate (consumedLen + (encChunk c).length) SM73TapeSym.mSep ++
          (cs.flatMap encChunk).map boolToTapeSym ++ (SM73TapeSym.b0 :: endSym)).length =
          x.length := by
        rw [← hlen_x]
        simp [curLeft, remSym, List.flatMap_cons, List.length_append, List.length_map, List.length_replicate]; omega
      have hih := interleaveWhile_runs S sameProg hsame chunks x hx pre8Cs hpre8 pre8 hpre8_eq
        endSym hend_bits cs (consumedLen + (encChunk c).length) (out ++ sep ++ c) hlen_next
        (by simp only [emitCells, sep, List.flatMap_cons, List.length_append,
              List.length_cons, List.length_nil, List.length_map,
              List.length_replicate] at hsp ⊢; omega)
      have heq_ih_in : pre8 ++ List.replicate (consumedLen + (encChunk c).length) SM73TapeSym.mSep ++
          (cs.flatMap encChunk).map boolToTapeSym ++ (SM73TapeSym.b0 :: endSym) =
          pre8 ++ List.replicate (consumedLen + (encChunk c).length) SM73TapeSym.mSep ++ restAfterC := by
        simp [restAfterC, List.append_assoc]
      have hl_ih_end : consumedLen + (encChunk c).length + (cs.flatMap encChunk).length =
          consumedLen + ((c :: cs).flatMap encChunk).length := by
        simp [List.flatMap_cons]; omega
      have hout_ih : (out ++ sep ++ c) ++ (cs.flatMap fun d => sep ++ d) =
          out ++ ((c :: cs).flatMap fun d => sep ++ d) := by
        simp [List.flatMap_cons, List.append_assoc]
      rw [heq_ih_in, hl_ih_end, hout_ih] at hih
      exact BlockRunsTo.while_true hc
        (BlockRunsTo.seq hs1 (BlockRunsTo.seq hs2 (BlockRunsTo.seq hs3
          (BlockRunsTo.seq hs4 (BlockRunsTo.seq hs5 (BlockRunsTo.seq hs6 hs7)))))) hih
private theorem interleaveWith_cons_eq {α : Type*} (sep : List α) (c0 : List α) (cs : List (List α)) :
    interleaveWith sep (c0 :: cs) = c0 ++ (cs.flatMap fun c => sep ++ c) := by
  induction cs generalizing c0 with
  | nil => simp [interleaveWith]
  | cons c1 cs ih => simp [interleaveWith, ih c1, List.append_assoc]
private theorem interleaveFrom8_runs (S : ℕ) (sameProg : EmitProg) (hsame : sameProg.PureCount)
    (chunks : List (List Bool)) (pad : ℕ) (out : List Bool)
    (h8 : 8 < chunks.length)
    (hsp : (emitCells
      (((chunks.take 8).flatMap encChunk).map boolToTapeSym ++
        List.replicate ((chunks.drop 8).flatMap encChunk).length SM73TapeSym.mSep ++
        (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1))
      (out ++ interleaveWith (sameProg.eval chunks (encodeDiagInput chunks pad))
        (chunks.drop 8))).length < S) :
    BlockRunsTo (B_interleaveFrom8 (compileEmitProg sameProg)) S
      (emitCells ((encodeDiagInput chunks pad).map boolToTapeSym) out).length
      (listTape (emitCells ((encodeDiagInput chunks pad).map boolToTapeSym) out))
      (emitCells
        (((chunks.take 8).flatMap encChunk).map boolToTapeSym ++
          List.replicate ((chunks.drop 8).flatMap encChunk).length SM73TapeSym.mSep ++
          (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1))
        (out ++ interleaveWith (sameProg.eval chunks (encodeDiagInput chunks pad))
          (chunks.drop 8))).length
      (listTape (emitCells
        (((chunks.take 8).flatMap encChunk).map boolToTapeSym ++
          List.replicate ((chunks.drop 8).flatMap encChunk).length SM73TapeSym.mSep ++
          (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1))
        (out ++ interleaveWith (sameProg.eval chunks (encodeDiagInput chunks pad))
          (chunks.drop 8)))) := by
  let x := encodeDiagInput chunks pad; let pre8 := ((chunks.take 8).flatMap encChunk).map boolToTapeSym
  have hdrop_ne : chunks.drop 8 ≠ [] := by simp [List.drop_eq_nil_iff]; omega
  rcases hd8 : chunks.drop 8 with _ | ⟨c0, cs⟩
  · exact absurd hd8 hdrop_ne
  · rw [hd8] at hsp; rw [interleaveWith_cons_eq] at hsp ⊢
    change (emitCells (pre8 ++ List.replicate ((c0 :: cs).flatMap encChunk).length SM73TapeSym.mSep ++
      (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1))
      (out ++ (c0 ++ (cs.flatMap fun c => sameProg.eval chunks x ++ c)))).length < S at hsp
    have hx_pos : 1 ≤ x.length := by simp [x, encodeDiagInput]; omega
    have hx_split : x.map boolToTapeSym = pre8 ++ (encChunk c0).map boolToTapeSym ++
        ((cs.flatMap encChunk).map boolToTapeSym ++ (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1)) := by
      have hc_sp : chunks = chunks.take 8 ++ (c0 :: cs) := by
        rw [← hd8]; exact (List.take_append_drop 8 chunks).symm
      dsimp only [x, encodeDiagInput, pre8]
      conv_lhs => rw [hc_sp]
      simp [List.flatMap_append, List.flatMap_cons, List.map_append, boolToTapeSym, List.append_assoc]
    have hsp0 : (emitCells (x.map boolToTapeSym) out).length < S := by
      rw [hx_split]
      simp only [emitCells, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, List.length_map, List.length_replicate] at hsp ⊢; omega
    have hs1 := goLeftWall0_runs S (x.map boolToTapeSym) out
      (fun a ha => (map_boolToTapeSym_not_special x ha).1) hsp0
    have hs2 := BlockRunsTo.moveId S .right (listTape (emitCells (x.map boolToTapeSym) out)) 0 1 rfl
      (by simp [emitCells] at hsp0; omega) (by simp [emitCells] at hsp0; omega)
    have hpre8_len : (chunks.take 8).length = 8 := List.length_take_of_le (by omega)
    have hmap_pre8 : pre8.map (unmaskSym .b0) = ((chunks.take 8).flatMap encChunk).map boolToTapeSym := by
      dsimp only [pre8]; rw [List.map_map]; apply List.map_congr_left; intro b _; cases b <;> rfl
    let restAfterC0 := (cs.flatMap encChunk).map boolToTapeSym ++
      (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1)
    have heq_x3 : pre8 ++ ((encChunk c0).map boolToTapeSym ++ restAfterC0) = x.map boolToTapeSym := by
      rw [hx_split]; simp [restAfterC0, List.append_assoc]
    have hs3 := skipChunks_runs S .b0 (chunks.take 8) [] pre8
      ((encChunk c0).map boolToTapeSym ++ restAfterC0) out hmap_pre8
      (by simp only [List.nil_append]; rw [heq_x3]; exact hsp0)
    rw [hpre8_len] at hs3; simp only [List.nil_append] at hs3; rw [heq_x3] at hs3
    have hns_c0 : ∀ a ∈ restAfterC0, a ≠ .wall ∧ a ≠ .sep := fun a ha => by
      simp only [restAfterC0, List.mem_append, List.mem_cons] at ha
      rcases ha with hc' | (rfl | he)
      · have hv := map_boolToTapeSym_not_special _ hc'; exact ⟨hv.1, hv.2.2.1⟩
      · exact ⟨by decide, by decide⟩
      · rw [List.eq_of_mem_replicate he]; decide
    have hsp_c0 : (emitCells (pre8 ++ (encChunk c0).map boolToTapeSym ++ restAfterC0)
        (out ++ c0)).length < S := by
      simp only [emitCells, restAfterC0, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil, List.length_map, List.length_replicate] at hsp ⊢; omega
    have hs4 := consumeOneChunk_runs S c0 pre8 restAfterC0 out hns_c0 hsp_c0
    have heq_x4 : pre8 ++ (encChunk c0).map boolToTapeSym ++ restAfterC0 = x.map boolToTapeSym := by
      rw [hx_split]
    rw [heq_x4] at hs4
    have hlen_after0 : (pre8 ++ List.replicate (encChunk c0).length SM73TapeSym.mSep ++
        (cs.flatMap encChunk).map boolToTapeSym ++
        (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1)).length = x.length := by
      have hxl : (x.map boolToTapeSym).length = x.length := List.length_map _; rw [← hxl, hx_split]
      simp [List.length_append, List.length_map, List.length_replicate]
    have hs5 := interleaveWhile_runs S sameProg hsame chunks x hx_pos (chunks.take 8) hpre8_len
      pre8 rfl (List.replicate pad SM73TapeSym.b1)
      (fun a ha => Or.inr (List.eq_of_mem_replicate ha))
      cs (encChunk c0).length (out ++ c0) hlen_after0
      (by simp only [emitCells, List.flatMap_cons, List.length_append,
            List.length_cons, List.length_nil, List.length_map,
            List.length_replicate] at hsp ⊢; omega)
    have heq_in5 : pre8 ++ List.replicate (encChunk c0).length SM73TapeSym.mSep ++
        (cs.flatMap encChunk).map boolToTapeSym ++
        (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1) =
        pre8 ++ List.replicate (encChunk c0).length SM73TapeSym.mSep ++ restAfterC0 := by
      simp [restAfterC0, List.append_assoc]
    have hl_end5 : (encChunk c0).length + (cs.flatMap encChunk).length =
        ((c0 :: cs).flatMap encChunk).length := by simp [List.flatMap_cons]
    rw [heq_in5, hl_end5, List.append_assoc out c0 _] at hs5
    let fl := pre8 ++ List.replicate ((c0 :: cs).flatMap encChunk).length SM73TapeSym.mSep ++
      (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1)
    let fo := out ++ (c0 ++ (cs.flatMap fun c => sameProg.eval chunks x ++ c))
    have hs6 := goRightBlankFromIn_runs S
      (pre8 ++ List.replicate ((c0 :: cs).flatMap encChunk).length SM73TapeSym.mSep)
      (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1) fo
      (fun a ha => by rcases List.mem_cons.mp ha with rfl | hp
                      · decide
                      · rw [List.eq_of_mem_replicate hp]; decide)
      (by simpa [fl, fo, List.append_assoc] using hsp)
    have hl6 : 1 + (pre8 ++ List.replicate ((c0 :: cs).flatMap encChunk).length SM73TapeSym.mSep).length =
        1 + pre8.length + ((c0 :: cs).flatMap encChunk).length := by simp; omega
    have heq6 : (pre8 ++ List.replicate ((c0 :: cs).flatMap encChunk).length SM73TapeSym.mSep) ++
        (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1) = fl := by simp [fl, List.append_assoc]
    rw [hl6, heq6] at hs6
    exact BlockRunsTo.seq hs1 (BlockRunsTo.seq hs2 (BlockRunsTo.seq hs3
      (BlockRunsTo.seq hs4 (BlockRunsTo.seq hs5 hs6))))

/-! ### `B_shiftLeftToZero` via `B_deleteFirstCell` -/
private def B_carryLeftToSep (initSym : SM73TapeSym) : TMBlock where
  Q := SM73TapeSym
  qStart := initSym
  step := fun carry g =>
    if g == .sep then (none, carry, .stay) else (some g, carry, .left)
private theorem carryLeftToSep_runs (S : ℕ) : ∀ (mid suf : List SM73TapeSym) (carry : SM73TapeSym),
      (∀ c ∈ mid, c ≠ .sep) →
      1 + mid.length + suf.length < S →
      BlockRunsTo (B_carryLeftToSep carry) S mid.length
        (listTape ([SM73TapeSym.sep] ++ mid ++ suf))
        0 (listTape (mid ++ carry :: suf)) := by
  intro mid
  induction mid using List.reverseRecOn with
  | nil =>
      intro suf carry _ hsp; simp only [List.append_nil, List.nil_append, List.length_nil, Nat.add_zero] at hsp ⊢
      have hcell0 : listTape (SM73TapeSym.sep :: suf) 0 = .sep :=
        listTape_get_sandwich [] .sep suf
      have hupd0 : Function.update (listTape (SM73TapeSym.sep :: suf)) 0 carry =
          listTape (carry :: suf) := by
        rw [update_listTape_lt (by simp)]; rfl
      refine ⟨1, le_refl 1, fun t ht => ?_, ?_, fun t ht => ?_⟩
      · obtain rfl : t = 0 := by omega
        rfl
      · dsimp only [runBlockFrom, stepBlock, B_carryLeftToSep, List.cons_append, List.nil_append]
        rw [hcell0]; simp [moveHeadNat, hupd0]
      · rcases Nat.eq_zero_or_pos t with rfl | _
        · dsimp [runBlockFrom]; omega
        · obtain rfl : t = 1 := by omega
          dsimp only [runBlockFrom, stepBlock, B_carryLeftToSep, List.cons_append, List.nil_append]
          rw [hcell0]; simp [moveHeadNat]; omega
  | append_singleton mid' g ih =>
      intro suf carry hno hsp; have hg_ne : g ≠ .sep := hno g (by simp)
      have hg_beq : (g == .sep) = false := beq_false_of_ne hg_ne
      let cells := [SM73TapeSym.sep] ++ (mid' ++ [g]) ++ suf
      have hpos : mid'.length + 1 = ([SM73TapeSym.sep] ++ mid').length := by simp
      have hcell : listTape cells (mid'.length + 1) = g := by
        have hc : cells = ([SM73TapeSym.sep] ++ mid') ++ [g] ++ suf := by
          simp [cells, List.append_assoc]
        rw [hc, hpos, listTape_get_sandwich]
      have hupd : Function.update (listTape cells) (mid'.length + 1) carry =
          listTape (SM73TapeSym.sep :: (mid' ++ carry :: suf)) := by
        have hc : cells = ([SM73TapeSym.sep] ++ mid') ++ [g] ++ suf := by
          simp [cells, List.append_assoc]
        rw [hc, hpos, update_listTape_lt (by simp), set_sandwich]; simp [List.append_assoc]
      obtain ⟨T, hT, hact, hexit, hsp_ih⟩ := ih (carry :: suf) g
        (fun c hc => hno c (by simp [hc])) (by simp at hsp ⊢; omega)
      let init0 := (some (B_carryLeftToSep carry).qStart, (mid' ++ [g]).length, listTape cells)
      let init1 := (some (B_carryLeftToSep g).qStart, mid'.length,
        listTape ([SM73TapeSym.sep] ++ mid' ++ (carry :: suf)))
      have h1 : runBlockFrom (B_carryLeftToSep carry) init0 1 = init1 := by
        dsimp only [runBlockFrom, stepBlock, B_carryLeftToSep, init0, init1]
        have hl : (mid' ++ [g]).length = mid'.length + 1 := by simp
        rw [hl, hcell, hg_beq]
        simp only [Bool.false_eq_true, ↓reduceIte, moveHeadNat, Nat.add_sub_cancel, hupd,
          List.cons_append, List.nil_append]
      have hsame : ∀ u, runBlockFrom (B_carryLeftToSep carry) init1 u =
          runBlockFrom (B_carryLeftToSep g) init1 u := by
        intro u; induction u with
        | zero => rfl
        | succ u ihu =>
          dsimp only [runBlockFrom]; rw [ihu]
          rcases runBlockFrom (B_carryLeftToSep g) init1 u with ⟨_ | _, _, _⟩ <;> rfl
      refine ⟨1 + T, by omega, fun t ht => ?_, ?_, fun t ht => ?_⟩
      · rcases Nat.eq_zero_or_pos t with rfl | _
        · rfl
        · rw [show t = 1 + (t - 1) by omega, runBlockFrom_add, h1, hsame]
          exact hact (t - 1) (by omega)
      · rw [runBlockFrom_add, h1, hsame, hexit]
        have heq_t : mid' ++ g :: carry :: suf = (mid' ++ [g]) ++ carry :: suf := by
          simp [List.append_assoc]
        rw [heq_t]; rfl
      · rcases Nat.eq_zero_or_pos t with rfl | _
        · dsimp [runBlockFrom, init0]; simp at hsp ⊢; omega
        · rw [show t = 1 + (t - 1) by omega, runBlockFrom_add, h1, hsame]
          exact hsp_ih (t - 1) (by omega)
private def B_deleteFirstCell : TMBlock := B_writeMove .sep .right ;;
  B_moveWhile (· != .blank) .right ;;
  B_step id .left ;;
  B_carryLeftToSep .blank
private theorem deleteFirstCell_runs (S : ℕ) (a : SM73TapeSym) (rest : List SM73TapeSym)
    (hrest : ∀ c ∈ rest, c ≠ .blank ∧ c ≠ .sep)
    (hsp : 1 + rest.length < S) :
    BlockRunsTo B_deleteFirstCell S 0 (listTape (a :: rest)) 0 (listTape rest) := by
  have hs1 : BlockRunsTo (B_writeMove .sep .right) S 0 (listTape (a :: rest))
      1 (listTape ([SM73TapeSym.sep] ++ rest)) := by
    have hw := BlockRunsTo.writeMove (S := S) (h₀ := 0) .sep .right (listTape (a :: rest))
      (by omega) (by simp [moveHeadNat]; omega)
    rw [update_listTape_lt (by simp)] at hw; exact hw
  have hs2 := moveWhile_right_to_blank (cond := (· != .blank)) (S := S)
    [SM73TapeSym.sep] rest (by decide) (fun c hc => bne_iff_ne.mpr (hrest c hc).1)
    (by simp; omega)
  simp only [List.length_singleton] at hs2
  have hs3 := BlockRunsTo.moveId S .left (listTape ([SM73TapeSym.sep] ++ rest))
    ([SM73TapeSym.sep] ++ rest).length rest.length
    (by simp [moveHeadNat]) (by simp; omega) (by omega)
  have hs4 := carryLeftToSep_runs S rest [] .blank (fun c hc => (hrest c hc).2)
    (by simp; omega)
  simp only [List.append_nil] at hs4; rw [listTape_append_blank] at hs4
  exact BlockRunsTo.seq hs1 (BlockRunsTo.seq hs2 (BlockRunsTo.seq hs3 hs4))
private def B_shiftLeftToZero : TMBlock := B_goLeftWall0 ;;
  B_deleteFirstCell ;;
  B_while (· != .wall) B_deleteFirstCell ;;
  B_deleteFirstCell
private theorem deleteUntilWall_runs (S : ℕ) : ∀ (left : List SM73TapeSym) (y : List Bool), ValidLeft left →
      (1 + left.length + 1 + y.length) < S →
      BlockRunsTo (B_while (· != .wall) B_deleteFirstCell) S 0
        (listTape (left ++ [SM73TapeSym.wall] ++ y.map boolToTapeSym))
        0 (listTape ([SM73TapeSym.wall] ++ y.map boolToTapeSym))
  | [], y, _, hsp => by
      simp only [List.nil_append, List.length_nil, Nat.add_zero] at hsp ⊢
      have hcell0 : listTape ([SM73TapeSym.wall] ++ y.map boolToTapeSym) 0 = .wall :=
        listTape_get_sandwich [] .wall (y.map boolToTapeSym)
      exact BlockRunsTo.while_false _ (by rw [hcell0]; decide) (by omega)
  | g :: left, y, hleft, hsp => by
      have hg : g = .b0 ∨ g = .b1 ∨ g = .mSep := hleft g List.mem_cons_self
      have hleft' : ValidLeft left := fun a ha => hleft a (List.mem_cons_of_mem _ ha)
      have hcell0 : listTape ((g :: left) ++ [SM73TapeSym.wall] ++ y.map boolToTapeSym) 0 = g :=
        listTape_get_sandwich [] g (left ++ [SM73TapeSym.wall] ++ y.map boolToTapeSym)
      have hc : (listTape ((g :: left) ++ [SM73TapeSym.wall] ++ y.map boolToTapeSym) 0 != .wall) = true := by
        rw [hcell0]; rcases hg with rfl | rfl | rfl <;> decide
      have hdf := deleteFirstCell_runs S g (left ++ [SM73TapeSym.wall] ++ y.map boolToTapeSym)
        (fun a ha => by
          simp only [List.mem_append, List.mem_singleton] at ha
          rcases ha with (hl | rfl) | hy
          · have hv := validLeft_not_special hleft' hl; exact ⟨hv.2.1, hv.2.2.1⟩
          · exact ⟨by decide, by decide⟩
          · have hv := map_boolToTapeSym_not_special y hy; exact ⟨hv.2.1, hv.2.2.1⟩)
        (by simp at hsp ⊢; omega)
      have hih := deleteUntilWall_runs S left y hleft' (by simp at hsp ⊢; omega)
      have heq : (g :: left) ++ [SM73TapeSym.wall] ++ y.map boolToTapeSym =
          g :: (left ++ [SM73TapeSym.wall] ++ y.map boolToTapeSym) := rfl
      rw [heq]; exact BlockRunsTo.while_true hc hdf hih
private theorem shiftLeftToZero_runs (S : ℕ) (D : SM73TM) (left : List SM73TapeSym) (y : List Bool)
    (hleft : ValidLeft left)
    (hsp : (emitCells left y).length < S) :
    BlockRunsTo B_shiftLeftToZero S (emitCells left y).length (listTape (emitCells left y))
      0 (initUnbounded D y).tape := by
  rw [initUnbounded_tape_eq_listTape]
  have hs1 := goLeftWall0_runs S left y (fun a ha => (validLeft_not_special hleft ha).1) hsp
  have heq_e : emitCells left y =
      SM73TapeSym.wall :: (left ++ [SM73TapeSym.wall] ++ y.map boolToTapeSym) := by
    simp [emitCells, List.append_assoc]
  have hs2 := deleteFirstCell_runs S .wall (left ++ [SM73TapeSym.wall] ++ y.map boolToTapeSym)
    (fun a ha => by
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with (hl | rfl) | hy
      · have hv := validLeft_not_special hleft hl; exact ⟨hv.2.1, hv.2.2.1⟩
      · exact ⟨by decide, by decide⟩
      · have hv := map_boolToTapeSym_not_special y hy; exact ⟨hv.2.1, hv.2.2.1⟩)
    (by simp [emitCells] at hsp ⊢; omega)
  rw [← heq_e] at hs2; have hs3 := deleteUntilWall_runs S left y hleft (by simp [emitCells] at hsp ⊢; omega)
  have hs4 := deleteFirstCell_runs S .wall (y.map boolToTapeSym)
    (fun a ha => by have hv := map_boolToTapeSym_not_special y ha; exact ⟨hv.2.1, hv.2.2.1⟩)
    (by simp [emitCells] at hsp ⊢; omega)
  exact BlockRunsTo.seq hs1 (BlockRunsTo.seq hs2 (BlockRunsTo.seq hs3 hs4))

/-! ### `B_diagPrep`, Quadratic Size Bound, and Flagship Theorem 1 -/
/-- Complete preprocessing `TMBlock` transforming `encodeDiagInput (diagChunks M₀ (k₀ + 1)) pad` into `encodeSFRegex
  (nonAcceptingCompRegexFive M₀ x (k₀ + 1))` (plus optional `encodeSFRegex .sigmaStar`) at cell `0` with all cells to
  the right blank! Notice `B_diagPrep` depends ONLY on `k₀` and `appendSigmaStar`, NEVER on `M₀`! -/
def B_diagPrep (k₀ : ℕ) (appendSigmaStar : Bool) : TMBlock := let k' := k₀ + 1
  let K := k' + 3
  B_initWalls ;;
  compileEmitProg (emitPreCompProg k₀) ;;
  B_interleaveFrom8 (compileEmitProg (emitSameProg K k' (by omega))) ;;
  (if appendSigmaStar then B_appendBits (encodeSFRegex .sigmaStar) else B_nop) ;;
  B_shiftLeftToZero
/-- Diagonalization machine prepending `B_diagPrep k₀ appendSigmaStar` onto a candidate decider `D`. -/
noncomputable def diagMachine (D : SM73TM) (k₀ : ℕ) (appendSigmaStar : Bool) : SM73TM :=
  prependBlock (B_diagPrep k₀ appendSigmaStar) D
private theorem buildInterleavedChunks_length_pos : ∀ (pre : List Bool) (pes : List (List Bool × List Bool)),
      1 ≤ (buildInterleavedChunks pre pes).length
  | _, [] => by simp [buildInterleavedChunks]
  | _, [(_, _)] => by simp [buildInterleavedChunks]
  | _, (_, _) :: _ :: _ => by simp [buildInterleavedChunks]
private theorem diagChunks_len_gt_8 (M₀ : SM73TM) (k' : ℕ) : 8 < (diagChunks M₀ k').length := by
  dsimp only [diagChunks]
  have h1 := buildInterleavedChunks_length_pos
    ((compBoundaryClauses M₀ k').flatMap fun e => [false, true, true] ++ encK (k' + 3) e)
    ((compIntPairs M₀ k').map fun p => (intWrapPre k' p.1, intWrapPost M₀ k' p.2))
  simp only [List.length_append, List.length_cons, List.length_nil]; omega
private theorem diagPrep_runs (S : ℕ) (D : SM73TM) (k₀ : ℕ) (appendSigmaStar : Bool) (pad : ℕ)
    (hsp : (encodeDiagInput (diagChunks (diagMachine D k₀ appendSigmaStar) (k₀ + 1)) pad).length +
      (encodeSFRegex (nonAcceptingCompRegexFive (diagMachine D k₀ appendSigmaStar)
        (encodeDiagInput (diagChunks (diagMachine D k₀ appendSigmaStar) (k₀ + 1)) pad) (k₀ + 1)) ++
        (if appendSigmaStar then encodeSFRegex .sigmaStar else [])).length + 3 < S) :
    BlockRunsTo (B_diagPrep k₀ appendSigmaStar) S
      0 (initUnbounded (diagMachine D k₀ appendSigmaStar)
          (encodeDiagInput (diagChunks (diagMachine D k₀ appendSigmaStar) (k₀ + 1)) pad)).tape
      0 (initUnbounded D
          (encodeSFRegex (nonAcceptingCompRegexFive (diagMachine D k₀ appendSigmaStar)
            (encodeDiagInput (diagChunks (diagMachine D k₀ appendSigmaStar) (k₀ + 1)) pad) (k₀ + 1)) ++
            (if appendSigmaStar then encodeSFRegex .sigmaStar else []))).tape := by
  let M₀ := diagMachine D k₀ appendSigmaStar; let k' := k₀ + 1; let chunks := diagChunks M₀ k'
  let x := encodeDiagInput chunks pad; let E := nonAcceptingCompRegexFive M₀ x k'
  let y := encodeSFRegex E ++ (if appendSigmaStar then encodeSFRegex .sigmaStar else [])
  change x.length + y.length + 3 < S at hsp
  have hx_pos : 1 ≤ x.length := by simp [x, encodeDiagInput]; omega
  have h8 : 8 < chunks.length := diagChunks_len_gt_8 M₀ k'; let K := k' + 3
  let outPre := (emitPreCompProg k₀).eval chunks x
  let outSame := interleaveWith ((emitSameProg K k' (by omega)).eval chunks x) (chunks.drop 8)
  have heval_eq : outPre ++ outSame = encodeSFRegex E := emitCompRegex_eval_eq M₀ k₀ x hx_pos
  have hlen_E_le : (encodeSFRegex E).length ≤ y.length := by simp [y]
  have hlen_pre_le : outPre.length ≤ y.length := by
    have h1 : outPre.length ≤ (outPre ++ outSame).length := by simp
    rw [heval_eq] at h1; omega
  have hs1 := initWalls_runs S M₀ x hx_pos (by simp [emitCells]; omega)
  have hcomp_pre : CompatibleLeft chunks x (x.map boolToTapeSym) (emitPreCompProg k₀) := by
    have hx_eq : x = chunks.flatMap encChunk ++ ([false] ++ List.replicate pad true) := by
      simp [x, encodeDiagInput, List.append_assoc]
    rw [hx_eq]
    exact maxChunkLt_compatibleLeft chunks _
      (maxChunkLt_mono (le_of_lt h8) (emitPreCompProg_maxChunkLt k₀))
  have hs2 := compileEmitProg_runs S chunks x (x.map boolToTapeSym) hx_pos (List.length_map _)
    (fun a ha => by
      rcases List.mem_map.mp ha with ⟨b, _, rfl⟩
      rcases boolToTapeSym_bits b with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1))
    (emitPreCompProg k₀) [] hcomp_pre
    (by change (emitCells (x.map boolToTapeSym) ([] ++ outPre)).length < S
        simp only [emitCells, List.nil_append, List.length_append, List.length_cons,
          List.length_nil, List.length_map]; omega)
  simp only [List.nil_append] at hs2; let pre8 := ((chunks.take 8).flatMap encChunk).map boolToTapeSym
  let finalLeft := pre8 ++ List.replicate ((chunks.drop 8).flatMap encChunk).length SM73TapeSym.mSep ++
    (SM73TapeSym.b0 :: List.replicate pad SM73TapeSym.b1)
  have hfl_len : finalLeft.length = x.length := by
    have hc_sp : chunks = chunks.take 8 ++ chunks.drop 8 := (List.take_append_drop 8 chunks).symm
    have hflat : (chunks.flatMap encChunk).length =
        ((chunks.take 8).flatMap encChunk).length + ((chunks.drop 8).flatMap encChunk).length := by
      conv_lhs => rw [hc_sp, List.flatMap_append]
      exact List.length_append
    simp only [finalLeft, pre8, x, encodeDiagInput, List.length_append, List.length_cons,
      List.length_nil, List.length_map, List.length_replicate, hflat]
    omega
  have hfl_valid : ValidLeft finalLeft := fun a ha => by
    dsimp only [finalLeft, pre8] at ha; simp only [List.mem_append, List.mem_replicate, List.mem_cons] at ha
    rcases ha with (hp | ⟨_, rfl⟩) | (rfl | ⟨_, rfl⟩)
    · rcases List.mem_map.mp hp with ⟨b, _, rfl⟩
      rcases boolToTapeSym_bits b with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have hs3 := interleaveFrom8_runs S (emitSameProg K k' (by omega))
    (emitSameProg_pureCount K k' (by omega)) chunks pad outPre h8
    (by change (emitCells finalLeft (outPre ++ outSame)).length < S
        rw [heval_eq]
        simp only [emitCells, List.length_append, List.length_cons, List.length_nil, List.length_map, hfl_len]; omega)
  change BlockRunsTo _ S _ _ (emitCells finalLeft (outPre ++ outSame)).length
    (listTape (emitCells finalLeft (outPre ++ outSame))) at hs3
  rw [heval_eq] at hs3
  have hs4 : BlockRunsTo
      (if appendSigmaStar then B_appendBits (encodeSFRegex .sigmaStar) else B_nop)
      S (emitCells finalLeft (encodeSFRegex E)).length
      (listTape (emitCells finalLeft (encodeSFRegex E)))
      (emitCells finalLeft y).length (listTape (emitCells finalLeft y)) := by
    cases appendSigmaStar
    · simp only [Bool.false_eq_true, ↓reduceIte, y, List.append_nil]
      exact BlockRunsTo.nop _ (by simp [emitCells, hfl_len]; omega)
    · simp only [↓reduceIte, y]
      exact appendBits_runs S finalLeft (encodeSFRegex .sigmaStar) (encodeSFRegex E)
        (by simp [emitCells, hfl_len, y] at hsp ⊢; omega)
  have hs5 := shiftLeftToZero_runs S D finalLeft y hfl_valid
    (by simp [emitCells, hfl_len]; omega)
  exact BlockRunsTo.seq hs1 (BlockRunsTo.seq hs2 (BlockRunsTo.seq hs3 (BlockRunsTo.seq hs4 hs5)))
private theorem length_replicate_flatten {α : Type*} :
    ∀ (n : ℕ) (bs : List α), (List.replicate n bs).flatten.length = n * bs.length
  | 0, _ => by simp
  | n + 1, bs => by
      rw [List.replicate_succ, List.flatten_cons, List.length_append,
        length_replicate_flatten n bs, Nat.add_mul, Nat.one_mul, Nat.add_comm]
private theorem nat_le_sum_of_mem : ∀ {xs : List ℕ} {a : ℕ}, a ∈ xs → a ≤ xs.sum
  | [], _, h => nomatch h
  | x :: xs, a, h => by
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hm
      · omega
      · have := nat_le_sum_of_mem hm; omega
/-- Coefficient bound for `EmitOpInner`: `(op.eval chunks m i).length ≤ m * op.coeff C`. -/
def _root_.PNP.SM73NonElementaryLowerBoundTheorem.EmitOpInner.coeff (C : ℕ) : EmitOpInner → ℕ
  | .lit bs | .repeatBefore bs | .repeatAfter bs => bs.length
  | .fixedChunk _ => C
private theorem EmitOpInner.length_eval_le (chunks : List (List Bool)) (C m i : ℕ)
    (hm : 1 ≤ m) (hi : i < m) (hC : ∀ c ∈ chunks, c.length ≤ C) :
    ∀ op : EmitOpInner, (op.eval chunks m i).length ≤ m * op.coeff C
  | .lit bs => by
      dsimp only [EmitOpInner.eval, EmitOpInner.coeff]; exact le_trans (by simp) (Nat.mul_le_mul_right bs.length hm)
  | .repeatBefore bs => by
      dsimp only [EmitOpInner.eval, EmitOpInner.coeff]; rw [length_replicate_flatten]
      exact Nat.mul_le_mul_right bs.length (le_of_lt hi)
  | .repeatAfter bs => by
      dsimp only [EmitOpInner.eval, EmitOpInner.coeff]; rw [length_replicate_flatten]
      exact Nat.mul_le_mul_right bs.length (by omega)
  | .fixedChunk idx => by
      dsimp only [EmitOpInner.eval, EmitOpInner.coeff]
      have hle : (chunks.getD idx []).length ≤ C := by
        by_cases hlt : idx < chunks.length
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hC _ (List.getElem_mem _)
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      exact le_trans hle (le_trans (by simp) (Nat.mul_le_mul_right C hm))
/-- Quadratic coefficient for `EmitProg`: `(p.eval chunks x).length ≤ p.coeff C * (m * m)`. -/
def _root_.PNP.SM73NonElementaryLowerBoundTheorem.EmitProg.coeff (C : ℕ) : EmitProg → ℕ
  | .nop => 0
  | .seq p₁ p₂ => p₁.coeff C + p₂.coeff C
  | .lit bs | .repeatAll bs => bs.length
  | .fixedChunk _ => C
  | .loopM body =>
      ([false, true].flatMap fun f => [false, true].flatMap fun l => [false, true].map fun b =>
        ((body f l b).map (EmitOpInner.coeff C)).sum).sum
private theorem EmitProg.length_eval_le (chunks : List (List Bool)) (x : List Bool) (C : ℕ)
    (hx : 1 ≤ x.length) (hC : ∀ c ∈ chunks, c.length ≤ C) :
    ∀ p : EmitProg, (p.eval chunks x).length ≤ p.coeff C * (x.length * x.length)
  | .nop => by simp [EmitProg.eval, EmitProg.coeff]
  | .seq p₁ p₂ => by
      dsimp only [EmitProg.eval, EmitProg.coeff]; rw [List.length_append, Nat.add_mul]
      exact Nat.add_le_add (EmitProg.length_eval_le chunks x C hx hC p₁)
        (EmitProg.length_eval_le chunks x C hx hC p₂)
  | .lit bs => by
      dsimp only [EmitProg.eval, EmitProg.coeff]; have h1 : 1 ≤ x.length * x.length := Nat.mul_pos hx hx
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left bs.length h1
  | .repeatAll bs => by
      dsimp only [EmitProg.eval, EmitProg.coeff]; rw [length_replicate_flatten]
      have hle : x.length ≤ x.length * x.length := by simpa using Nat.mul_le_mul_left x.length hx
      calc x.length * bs.length = bs.length * x.length := Nat.mul_comm _ _
        _ ≤ bs.length * (x.length * x.length) := Nat.mul_le_mul_left _ hle
  | .fixedChunk idx => by
      dsimp only [EmitProg.eval, EmitProg.coeff]
      have hle : (chunks.getD idx []).length ≤ C := by
        by_cases hlt : idx < chunks.length
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; exact hC _ (List.getElem_mem _)
        · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
      have h1 : 1 ≤ x.length * x.length := Nat.mul_pos hx hx
      exact le_trans hle (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left C h1)
  | .loopM body => by
      dsimp only [EmitProg.eval, EmitProg.coeff]
      let B := ([false, true].flatMap fun f => [false, true].flatMap fun l =>
        [false, true].map fun b => ((body f l b).map (EmitOpInner.coeff C)).sum).sum
      have hB_le : ∀ f l b, ((body f l b).map (EmitOpInner.coeff C)).sum ≤ B := by
        intro f l b; dsimp only [B]; cases f <;> cases l <;> cases b <;> simp <;> omega
      have hinner : ∀ (ops : List EmitOpInner) (i : Fin x.length),
          ((ops.map (EmitOpInner.eval chunks x.length i.val)).flatten).length ≤
            x.length * (ops.map (EmitOpInner.coeff C)).sum := by
        intro ops i
        induction ops with
        | nil => simp
        | cons op ops ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.sum_cons, Nat.mul_add]
          exact Nat.add_le_add (EmitOpInner.length_eval_le chunks C x.length i.val hx i.isLt hC op) ih
      have hsum_le : ∀ (is : List (Fin x.length)),
          ((is.map fun i => ((body (i.val == 0) (i.val + 1 == x.length) x[i.val]).map
            (EmitOpInner.eval chunks x.length i.val)).flatten).flatten).length ≤
            is.length * (x.length * B) := by
        intro is; induction is with
        | nil => simp
        | cons i is ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
          have hi_b : (((body (i.val == 0) (i.val + 1 == x.length) x[i.val]).map
              (EmitOpInner.eval chunks x.length i.val)).flatten).length ≤ x.length * B :=
            le_trans (hinner _ i) (Nat.mul_le_mul_left _ (hB_le _ _ _))
          omega
      calc (((List.finRange x.length).map fun i =>
              ((body (i.val == 0) (i.val + 1 == x.length) x[i.val]).map
                (EmitOpInner.eval chunks x.length i.val)).flatten).flatten).length
          ≤ (List.finRange x.length).length * (x.length * B) := hsum_le _
        _ = B * (x.length * x.length) := by rw [List.length_finRange]; ring
private theorem length_interleaveWith_le {α : Type*} (sep : List α) : ∀ cs : List (List α),
      (interleaveWith sep cs).length ≤ (cs.map List.length).sum + cs.length * sep.length
  | [] => by simp [interleaveWith]
  | [c] => by simp [interleaveWith]
  | c :: c' :: cs => by
      have ih := length_interleaveWith_le sep (c' :: cs)
      simp only [interleaveWith, List.length_append, List.map_cons, List.sum_cons,
        List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega
private theorem length_encodeSFRegex_nonAccepting_bounds (M₀ : SM73TM) (k₀ : ℕ) :
    ∃ D₀ : ℕ, 1 ≤ D₀ ∧ ∀ (x : List Bool), 1 ≤ x.length →
      3 * x.length ≤ (encodeSFRegex (nonAcceptingCompRegexFive M₀ x (k₀ + 1))).length ∧
      (encodeSFRegex (nonAcceptingCompRegexFive M₀ x (k₀ + 1))).length ≤
        D₀ * (x.length * x.length) := by
  let k' := k₀ + 1; let K := k' + 3; let chunks := diagChunks M₀ k'; let C := (chunks.map List.length).sum
  let pPre := emitPreCompProg k₀; let pSame := emitSameProg K k' (by omega)
  refine ⟨1 + pPre.coeff C + C + chunks.length * pSame.coeff C, by omega, fun x hx => ?_⟩
  have heq : pPre.eval chunks x ++ interleaveWith (pSame.eval chunks x) (chunks.drop 8) =
      encodeSFRegex (nonAcceptingCompRegexFive M₀ x k') := emitCompRegex_eval_eq M₀ k₀ x hx
  have hC : ∀ c ∈ chunks, c.length ≤ C := fun c hc =>
    nat_le_sum_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
  constructor
  · have hper_ge : 3 * x.length ≤ ((emitPerCellProg k₀).eval chunks x).length := by
      dsimp only [emitPerCellProg, EmitProg.eval]
      have hall : ∀ (is : List (Fin x.length)) (f : Fin x.length → List Bool),
          (∀ i, 3 ≤ (f i).length) → 3 * is.length ≤ ((is.map f).flatten).length := by
        intro is f hf; induction is with
        | nil => simp
        | cons i is ih =>
          simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]; have := hf i; omega
      have h3_le : ∀ i : Fin x.length,
          3 ≤ (((([EmitOpInner.lit [false, true, true]] ++
            inConcat (inConst (k₀ + 1 + 3) (.char (.mark ⟨k₀ + 1 + 2, by omega⟩)))
              (inConcat (inConst (k₀ + 1 + 3) (.char (.mark ⟨k₀ + 1 + 1, by omega⟩)))
                (inConcat (inPowBefore (k₀ + 1 + 3) (blkK (k₀ + 1 + 3) (k₀ + 1 + 1) (by omega)))
                  (inConcat (inConst (k₀ + 1 + 3) (noMarkGe (k₀ + 1 + 3) (k₀ + 1 + 1)))
                    (inConcat [.fixedChunk (if i.val == 0 then if x[i.val] then 5 else 4 else if x[i.val] then 7 else
                      6)]
                      (inConcat (inConst (k₀ + 1 + 3) (.char (.mark ⟨k₀ + 1 + 1, by omega⟩)))
                        (inConst (k₀ + 1 + 3) .sigmaStar)))))))).map
              (EmitOpInner.eval chunks x.length i.val)).flatten).length := fun i => by
        rw [List.singleton_append, List.map_cons, EmitOpInner.eval, List.flatten_cons, List.length_append]
        simp only [List.length_cons, List.length_nil]; omega
      have hge := hall (List.finRange x.length) _ h3_le; rw [List.length_finRange] at hge; exact hge
    have hpre_ge : ((emitPerCellProg k₀).eval chunks x).length ≤ (pPre.eval chunks x).length := by
      dsimp only [pPre, emitPreCompProg, EmitProg.eval]; simp only [List.length_append]; omega
    rw [← heq, List.length_append]; omega
  · rw [← heq, List.length_append]; have h1 := EmitProg.length_eval_le chunks x C hx hC pPre
    have h2 := EmitProg.length_eval_le chunks x C hx hC pSame
    have h3 := length_interleaveWith_le (pSame.eval chunks x) (chunks.drop 8)
    have hd_sum : ((chunks.drop 8).map List.length).sum ≤ C := by
      have hsp : chunks = chunks.take 8 ++ chunks.drop 8 := (List.take_append_drop 8 chunks).symm
      dsimp only [C]; conv_rhs => rw [hsp, List.map_append, List.sum_append]
      omega
    have hd_len : (chunks.drop 8).length ≤ chunks.length := by simp
    have hm1 : 1 ≤ x.length * x.length := Nat.mul_pos hx hx
    have hC_m : C ≤ C * (x.length * x.length) := by
      simpa [Nat.mul_comm] using Nat.mul_le_mul_left C hm1
    have hmul_s : (chunks.drop 8).length * (pSame.eval chunks x).length ≤
        (chunks.length * pSame.coeff C) * (x.length * x.length) := by
      calc (chunks.drop 8).length * (pSame.eval chunks x).length
          ≤ chunks.length * (pSame.coeff C * (x.length * x.length)) := Nat.mul_le_mul hd_len h2
        _ = (chunks.length * pSame.coeff C) * (x.length * x.length) := by rw [Nat.mul_assoc]
    calc (pPre.eval chunks x).length + (interleaveWith (pSame.eval chunks x) (chunks.drop 8)).length
        ≤ pPre.coeff C * (x.length * x.length) +
            (C + (chunks.length * pSame.coeff C) * (x.length * x.length)) := by omega
      _ ≤ (1 + pPre.coeff C + C + chunks.length * pSame.coeff C) * (x.length * x.length) := by
          simp only [Nat.add_mul, Nat.one_mul]; omega
private theorem three_mul_le_two_pow : ∀ k : ℕ, 3 * (k + 4) ≤ 2 ^ (k + 4)
  | 0 => by decide
  | k + 1 => by
      have ih := three_mul_le_two_pow k
      have h4 : 16 ≤ 2 ^ (k + 4) := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ k + 4)
      have hsucc : 2 ^ (k + 1 + 4) = 2 ^ (k + 4) + 2 ^ (k + 4) := by
        rw [show k + 1 + 4 = (k + 4) + 1 by omega, Nat.pow_succ]; omega
      omega
private theorem quad_lt_two_pow_two_pow {C₀ m : ℕ} (hm : C₀ + 4 ≤ m) : C₀ * (m * m) < 2 ^ (2 ^ m) := by
  have h1 : C₀ < 2 ^ C₀ := Nat.lt_two_pow_self; have h2 : m < 2 ^ m := Nat.lt_two_pow_self
  have hm_pos : 0 < m * m := Nat.mul_pos (by omega) (by omega)
  have hprod : C₀ * (m * m) < 2 ^ C₀ * (2 ^ m * 2 ^ m) := by
    have hm_sq : m * m < 2 ^ m * 2 ^ m := Nat.mul_lt_mul_of_lt_of_lt h2 h2
    calc C₀ * (m * m) < 2 ^ C₀ * (m * m) := Nat.mul_lt_mul_of_pos_right h1 hm_pos
      _ ≤ 2 ^ C₀ * (2 ^ m * 2 ^ m) := Nat.mul_le_mul_left _ (le_of_lt hm_sq)
  have hexp : C₀ + m + m ≤ 2 ^ m := by
    have h3 := three_mul_le_two_pow (m - 4)
    rw [show m - 4 + 4 = m by omega] at h3; omega
  calc C₀ * (m * m) < 2 ^ C₀ * (2 ^ m * 2 ^ m) := hprod
    _ = 2 ^ (C₀ + m + m) := by rw [Nat.pow_add, Nat.pow_add, Nat.mul_assoc]
    _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by decide) hexp
private theorem self_le_tower : ∀ (k n : ℕ), n ≤ tower k n
  | 0, _ => le_refl _
  | k + 1, n => le_trans (self_le_tower k n) (le_of_lt Nat.lt_two_pow_self)
/-- **Stockmeyer–Meyer 1973 Sharp Diagonalization Lemma (Parameterized Universality / Equivalence):** For any fixed
  `k₀ : ℕ`, any candidate decider `D : SM73TM`, and any size threshold `N : ℕ`, if `D` correctly decides
  `SFRegexUniversality` on `encodeSFRegex E ++ (if appendSigmaStar ...)` for all `E : SFRegex FiveSym`, then there
  exists an expression `E` with `N ≤ E.size` on whose encoding `y` the machine `D` visits a tape cell `≥ max 1 (tower
  k₀ y.length)`! -/
theorem sm73_diag_space_violation_core (k₀ N : ℕ) (appendSigmaStar : Bool) (D : SM73TM) (hdec : ∀ E : SFRegex FiveSym,
      SFRegexUniversality E ↔ ∃ u : ℕ,
        (runUnbounded D (encodeSFRegex E ++ (if appendSigmaStar then encodeSFRegex .sigmaStar else [])) u).state =
          D.qAccept) :
    ∃ E : SFRegex FiveSym, N ≤ E.size ∧ ∃ u : ℕ,
      max 1 (tower k₀
        (encodeSFRegex E ++ (if appendSigmaStar then encodeSFRegex .sigmaStar else [])).length) ≤
        (runUnbounded D
          (encodeSFRegex E ++ (if appendSigmaStar then encodeSFRegex .sigmaStar else [])) u).head := by
  let M₀ := diagMachine D k₀ appendSigmaStar; let k' := k₀ + 1; let chunks := diagChunks M₀ k'
  obtain ⟨D₀, _, hD₀⟩ := length_encodeSFRegex_nonAccepting_bounds M₀ k₀
  let sigLen := (encodeSFRegex (.sigmaStar : SFRegex FiveSym)).length; let C₀ := D₀ + sigLen + 5
  let pad := 2 * N + C₀ + 4; let x := encodeDiagInput chunks pad; let m := x.length
  have hm_ge : 2 * N + C₀ + 4 ≤ m := by
    dsimp only [m, x, encodeDiagInput, pad]; simp [List.length_append, List.length_replicate]; omega
  have hx1 : 1 ≤ x.length := by omega
  let E := nonAcceptingCompRegexFive M₀ x k'
  let y := encodeSFRegex E ++ (if appendSigmaStar then encodeSFRegex .sigmaStar else [])
  obtain ⟨hE_lo, hE_hi⟩ := hD₀ x hx1; change 3 * m ≤ (encodeSFRegex E).length at hE_lo
  change (encodeSFRegex E).length ≤ D₀ * (m * m) at hE_hi
  have hE_size : N ≤ E.size := by
    have hb := (encodeSFRegex_length_bounds E).2; omega
  refine ⟨E, hE_size, ?_⟩; by_contra hno_viol
  have hD_lt : ∀ u : ℕ, (runUnbounded D y u).head < max 1 (tower k₀ y.length) := fun u =>
    Nat.lt_of_not_ge fun hge => hno_viol ⟨u, hge⟩
  let S := tower (k₀ + 2) m
  have hS_eq : S = tower k₀ (2 ^ (2 ^ m)) := by
    dsimp only [S]; rw [← tower_two_pow (k₀ + 1) m, ← tower_two_pow k₀ (2 ^ m)]
  have hquad : C₀ * (m * m) < 2 ^ (2 ^ m) := quad_lt_two_pow_two_pow (by omega)
  have hm_sq_pos : 1 ≤ m * m := Nat.mul_pos hx1 hx1
  have hm_le_sq : m ≤ m * m := by simpa using Nat.mul_le_mul_left m hx1
  have hy_len_le : y.length ≤ (D₀ + sigLen) * (m * m) := by
    have hsig : (if appendSigmaStar then encodeSFRegex (.sigmaStar : SFRegex FiveSym) else []).length ≤
        sigLen * (m * m) := by
      cases appendSigmaStar
      · simp
      · simpa [sigLen, Nat.mul_comm] using Nat.mul_le_mul_left sigLen hm_sq_pos
    dsimp only [y]; rw [List.length_append, Nat.add_mul]; exact Nat.add_le_add hE_hi hsig
  have hy_lt_pow : y.length < 2 ^ (2 ^ m) := by
    have : y.length ≤ C₀ * (m * m) := by
      calc y.length ≤ (D₀ + sigLen) * (m * m) := hy_len_le
        _ ≤ (D₀ + sigLen + 5) * (m * m) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hprep_lt_S : x.length + y.length + 3 < S := by
    have h1 : m + y.length + 3 ≤ C₀ * (m * m) := by
      calc m + y.length + 3 ≤ m + (D₀ + sigLen) * (m * m) + 3 * (m * m) := by omega
        _ ≤ 2 * (m * m) + (D₀ + sigLen) * (m * m) + 3 * (m * m) := by omega
        _ = C₀ * (m * m) := by dsimp only [C₀]; ring
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hquad (by rw [hS_eq]; exact self_le_tower k₀ _))
  have hmax_le_S : max 1 (tower k₀ y.length) ≤ S := by
    rw [hS_eq]; refine max_le ?_ (tower_mono_right k₀ (le_of_lt hy_lt_pow))
    exact tower_pos (by have := Nat.lt_two_pow_self (n := 2 ^ m); omega)
  have hDsp : ∀ u : ℕ, (runUnbounded D y u).head < S :=
    fun u => lt_of_lt_of_le (hD_lt u) hmax_le_S
  have hprep := diagPrep_runs S D k₀ appendSigmaStar pad hprep_lt_S
  obtain ⟨hM0_sp, hM0_iff⟩ := prependBlock_spec (B_diagPrep k₀ appendSigmaStar) D x y S hprep hDsp
  have hS_pos : 0 < S := tower_pos hx1; have hmax1 : max 1 x.length = m := Nat.max_eq_right hx1
  have huniv_iff : SFRegexUniversality E ↔ ¬ M₀.acceptsInSpace x S hS_pos := by
    have hu := nonAcceptingCompRegexFive_univ_iff M₀ x k'; simpa only [E, S, k', hmax1] using hu
  have hacc_iff : M₀.acceptsInSpace x S hS_pos ↔
      ∃ t : ℕ, (runUnbounded M₀ x t).state = M₀.qAccept :=
    acceptsInSpace_iff_unbounded_of_head_lt M₀ x S hS_pos hM0_sp
  have hdecE : SFRegexUniversality E ↔ ∃ u : ℕ, (runUnbounded D y u).state = D.qAccept := hdec E
  have hcontra : SFRegexUniversality E ↔ ¬ SFRegexUniversality E := by
    constructor
    · intro hU hU2; exact (huniv_iff.mp hU2) (hacc_iff.mpr (hM0_iff.mpr (hdecE.mp hU)))
    · intro hnU; exact (hdecE.mpr (hM0_iff.mp (hacc_iff.mp (Classical.not_not.mp (mt huniv_iff.mpr hnU)))))
  exact absurd (hcontra.mpr fun hU => hcontra.mp hU hU) (fun hU => hcontra.mp hU hU)
/-- **Stockmeyer–Meyer 1973 Flagship Theorem 1a (Infinitely Many Tower Space Violations for Star-Free Universality):**
  For every tower height `k₀ : ℕ`, every size threshold `N : ℕ`, and every `SM73TM` `D` deciding
  `SFRegexUniversalityLang`, there exists a star-free expression `E` with `N ≤ E.size` on whose binary encoding `D`
  visits a tape cell `≥ max 1 (tower k₀ |encode E|)`. -/
theorem sm73_sfregex_univ_infinitely_many_space_violations (k₀ N : ℕ) (D : SM73TM)
    (hdec : DecidesUnbounded D SFRegexUniversalityLang) :
    ∃ E : SFRegex FiveSym, N ≤ E.size ∧
      ∃ t : ℕ, max 1 (tower k₀ (encodeSFRegex E).length) ≤
        (runUnbounded D (encodeSFRegex E) t).head := by
  obtain ⟨E, hN, u, hviol⟩ := sm73_diag_space_violation_core k₀ N false D fun E => by
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    rw [← encode_mem_SFRegexUniversalityLang E, hdec (encodeSFRegex E)]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hviol; exact ⟨E, hN, u, hviol⟩
/-- **Stockmeyer–Meyer 1973 Flagship Theorem 1b (Infinitely Many Tower Space Violations for Star-Free Equivalence):**
  For every `k₀, N : ℕ` and every `SM73TM` `D` deciding `SFRegexEquivLang`, there exists a star-free expression `E`
  with `N ≤ E.size` such that on the pair `(E, Σ^*)` `D` visits a tape cell `≥ max 1 (tower k₀ |encode (E, Σ^*)|)`. -/
theorem sm73_sfregex_equiv_infinitely_many_space_violations (k₀ N : ℕ) (D : SM73TM)
    (hdec : DecidesUnbounded D SFRegexEquivLang) :
    ∃ E : SFRegex FiveSym, N ≤ E.size ∧
      ∃ t : ℕ, max 1 (tower k₀ (encodeSFRegex E ++ encodeSFRegex .sigmaStar).length) ≤
        (runUnbounded D (encodeSFRegex E ++ encodeSFRegex .sigmaStar) t).head := by
  obtain ⟨E, hN, u, hviol⟩ := sm73_diag_space_violation_core k₀ N true D fun E => by
    simp only [↓reduceIte]
    rw [← hdec (encodeSFRegex E ++ encodeSFRegex .sigmaStar), encode_mem_SFRegexEquivLang,
      SFRegex.sigmaStar_lang, SFRegexUniversality]
  simp only [↓reduceIte] at hviol; exact ⟨E, hN, u, hviol⟩
/-- **Star-Free Universality Is Non-Elementary in Space (`∉ DSPACE(tower k)` for every `k`):** -/
theorem sm73_sfregex_univ_not_in_dspace_tower (k : ℕ) : ¬ InDSpace SFRegexUniversalityLang (fun n => tower k n) := by
  rintro ⟨D, hdec, hsp⟩; obtain ⟨E, _, t, hge⟩ := sm73_sfregex_univ_infinitely_many_space_violations k 0 D hdec
  exact absurd (hsp (encodeSFRegex E) t) (not_lt_of_ge hge)
/-- **Star-Free Universality Is Non-Elementary in Time (`∉ DTIME(tower k)` for every `k`):** -/
theorem sm73_sfregex_univ_not_in_dtime_tower (k : ℕ) :
    ¬ InDTime SFRegexUniversalityLang (fun n => tower k n) := fun ht =>
  sm73_sfregex_univ_not_in_dspace_tower (k + 1) (sm73_dtime_tower_subset_dspace_tower_succ k ht)
/-- **Star-Free Equivalence Is Non-Elementary in Space (`∉ DSPACE(tower k)` for every `k`):** -/
theorem sm73_sfregex_equiv_not_in_dspace_tower (k : ℕ) : ¬ InDSpace SFRegexEquivLang (fun n => tower k n) := by
  rintro ⟨D, hdec, hsp⟩; obtain ⟨E, _, t, hge⟩ := sm73_sfregex_equiv_infinitely_many_space_violations k 0 D hdec
  exact absurd (hsp _ t) (not_lt_of_ge hge)
/-- **Star-Free Equivalence Is Non-Elementary in Time (`∉ DTIME(tower k)` for every `k`):** -/
theorem sm73_sfregex_equiv_not_in_dtime_tower (k : ℕ) : ¬ InDTime SFRegexEquivLang (fun n => tower k n) := fun ht =>
  sm73_sfregex_equiv_not_in_dspace_tower (k + 1) (sm73_dtime_tower_subset_dspace_tower_succ k ht)
/-- **Extended Regular Expression Universality Is Non-Elementary in Space (`∉ DSPACE(tower k)`):** -/
theorem sm73_eregexp_univ_not_in_dspace_tower (k : ℕ) : ¬ InDSpace ERegExpUniversalityLang (fun n => tower k n) := by
  rintro ⟨D, hdec, hsp⟩
  obtain ⟨E, _, t, hge⟩ := sm73_diag_space_violation_core k 0 false D fun E => by
    simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
    rw [← encodeSF_mem_ERegExpUniversalityLang E, hdec (encodeSFRegex E)]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil] at hge
  exact absurd (hsp (encodeSFRegex E) t) (not_lt_of_ge hge)
/-- **Extended Regular Expression Universality Is Non-Elementary in Time (`∉ DTIME(tower k)`):** -/
theorem sm73_eregexp_univ_not_in_dtime_tower (k : ℕ) :
    ¬ InDTime ERegExpUniversalityLang (fun n => tower k n) := fun ht =>
  sm73_eregexp_univ_not_in_dspace_tower (k + 1) (sm73_dtime_tower_subset_dspace_tower_succ k ht)
/-- **Extended Regular Expression Equivalence Is Non-Elementary in Space (`∉ DSPACE(tower k)`):** -/
theorem sm73_eregexp_equiv_not_in_dspace_tower (k : ℕ) : ¬ InDSpace ERegExpEquivLang (fun n => tower k n) := by
  rintro ⟨D, hdec, hsp⟩
  obtain ⟨E, _, t, hge⟩ := sm73_diag_space_violation_core k 0 true D fun E => by
    simp only [↓reduceIte]
    rw [← hdec (encodeSFRegex E ++ encodeSFRegex .sigmaStar), encodeSF_mem_ERegExpEquivLang,
      SFRegex.sigmaStar_lang, SFRegexUniversality]
  simp only [↓reduceIte] at hge; exact absurd (hsp _ t) (not_lt_of_ge hge)
/-- **Extended Regular Expression Equivalence Is Non-Elementary in Time (`∉ DTIME(tower k)`):** -/
theorem sm73_eregexp_equiv_not_in_dtime_tower (k : ℕ) : ¬ InDTime ERegExpEquivLang (fun n => tower k n) := fun ht =>
  sm73_eregexp_equiv_not_in_dspace_tower (k + 1) (sm73_dtime_tower_subset_dspace_tower_succ k ht)
/-- **Stockmeyer–Meyer 1973 Sharp 3-Tier Regular Expression Complexity Separation:**
1. **Tier 1 — Finite `{∪, ·}` Inequivalence (`NP`-complete):** linear `≤ max e₁.size e₂.size`
   witness length AND polynomial-size `3-SAT → FinRegex` inequivalence reduction.
2. **Tier 2 — Plain `{∪, ·, *}` Universality (`PSPACE`):** `2 ^ (2 * e.size)` DFA state upper
   bound and `< 2 ^ (2 * e.size)` shortest non-universality witness.
3. **Tier 3 — Star-Free `{∪, ·, ¬}` Universality (NON-ELEMENTARY):** decidable with
   `≤ tower (e.negDepth + 1) (2 * e.size)` DFA states for bounded negation depth, yet strictly
   outside `DSPACE(tower k)` and `DTIME(tower k)` for every fixed `k : ℕ` when negation depth is
   unbounded! -/
theorem sm73_three_tier_regex_complexity_separation : (∀ (n : ℕ) (φ : List (Clause3 n)),
      (cnf3ToFinRegex n φ).size ≤ φ.length * (4 * n + 2) + 1 ∧
      (CNF3Sat n φ ↔ (cnf3ToFinRegex n φ).lang ≠ (anyBitPow n).lang) ∧
      ((cnf3ToFinRegex n φ).lang ≠ (anyBitPow n).lang ↔
        ∃ w : List Bool, w.length = n ∧ finMatches (cnf3ToFinRegex n φ) w = false)) ∧
    (∀ e : PlainRegex FiveSym,
      (∃ D : SM73DFA FiveSym, D.lang = e.lang ∧ Fintype.card D.Q ≤ 2 ^ (2 * e.size)) ∧
      (e.lang ≠ Set.univ ↔ ∃ w ∉ e.lang, w.length < 2 ^ (2 * e.size))) ∧
    (∀ e : SFRegex FiveSym,
      (sfRegexToDFA e).lang = e.lang ∧
      Fintype.card (sfRegexToDFA e).Q ≤ tower (e.negDepth + 1) (2 * e.size)) ∧
    (∀ k : ℕ, ¬ InDSpace SFRegexUniversalityLang (fun n => tower k n) ∧
      ¬ InDTime SFRegexUniversalityLang (fun n => tower k n)) :=
  ⟨fun n φ =>
    let ⟨hs, _, hc, hw⟩ := sm73_finite_regex_inequiv_np_complete n φ
    ⟨hs, hc, hw⟩,
   plainRegex_dfa_and_nonuniv_witness,
   sfRegexToDFA_spec,
   fun k => ⟨sm73_sfregex_univ_not_in_dspace_tower k, sm73_sfregex_univ_not_in_dtime_tower k⟩⟩
/-- **Negation-Depth `0` (`PSPACE`) vs. Unbounded Negation-Depth (`NON-ELEMENTARY`) Sharpness:** Every `SFRegex
  FiveSym` with `e.negDepth = 0` has an equivalent DFA of size `≤ 2 ^ (2 * e.size)` (and non-universality witness `< 2
  ^ (2 * e.size)`), whereas allowing unbounded negation depth produces polynomial-size star-free expressions requiring
  `≥ tower k m + 1` DFA states for every `k : ℕ` and lifts `SFRegexUniversalityLang` outside `DSPACE(tower k)` for
  every `k : ℕ`! -/
theorem sm73_negDepth_zero_vs_unbounded_sharpness : (∀ e : SFRegex FiveSym, e.negDepth = 0 →
      (sfRegexToDFA e).lang = e.lang ∧
      Fintype.card (sfRegexToDFA e).Q ≤ 2 ^ (2 * e.size) ∧
      (e.lang ≠ Set.univ ↔ ∃ w ∉ e.lang, w.length < 2 ^ (2 * e.size))) ∧
    (∀ k : ℕ, ∃ E : SFRegex FiveSym,
      E.lang.Nonempty ∧
      (∀ D : SM73DFA FiveSym, D.lang = E.lang → tower k 1 + 1 ≤ Fintype.card D.Q) ∧
      ¬ InDSpace SFRegexUniversalityLang (fun n => tower k n)) := by
  refine ⟨fun e h0 => ?_, fun k => ?_⟩
  · obtain ⟨hl, hc⟩ := sfRegexToDFA_spec e; rw [h0] at hc
    have hc' : Fintype.card (sfRegexToDFA e).Q ≤ 2 ^ (2 * e.size) := hc; refine ⟨hl, hc', ?_⟩; constructor
    · intro hne
      have hne_c : (dfaCompl (sfRegexToDFA e)).lang.Nonempty := by
        rw [dfaCompl_lang, hl]; by_contra hall_empty; apply hne; ext x; simp only [Set.mem_univ, iff_true]
        exact Classical.not_not.mp fun hx => hall_empty ⟨x, hx⟩
      obtain ⟨w, hw, hlen⟩ := (dfaCompl (sfRegexToDFA e)).exists_short_word_lt_card hne_c
      rw [dfaCompl_lang, hl, Set.mem_compl_iff] at hw; exact ⟨w, hw, lt_of_lt_of_le hlen hc'⟩
    · rintro ⟨w, hw, _⟩ heq; exact hw (heq ▸ Set.mem_univ w)
  · obtain ⟨_, _, hne, _, _, hdfa, _⟩ := sfRegex_non_elementary_succinctness (m := 1) (k := k) (le_refl 1)
    exact ⟨.compl (nonYardstickRegexFive 1 k), hne, hdfa, sm73_sfregex_univ_not_in_dspace_tower k⟩

/-!
## Section 3: Cross-Module Bridges to `PNP` Complexity and Proof-Theory Landmarks
-/
section CKSBridge
open PNP.CKSAlternatingTMCore
open PNP.CKSAlternatingTimeVsSpaceCore
open PNP.CKSAPTimeEqPSPACETheorem
/-- Compiles any finite deterministic automaton `D : SM73DFA Bool` into a deterministic `TapeATM` over control states
  `D.Q ⊕ Bool` and trivial single-symbol work alphabet `Unit`. -/
def sm73DFAToTapeATM (D : SM73DFA Bool) : TapeATM (D.Q ⊕ Bool) Unit where
  mode
    | .inl _ => .exist
    | .inr true => .acc
    | .inr false => .rej
  start := .inl D.start
  blank := ()
  delta
    | .inl q, some b, () => [(.inl (D.step q b), (), .right, .stay)]
    | .inl q, none, () => [(.inr (D.accept q), (), .stay, .stay)]
    | .inr _, _, () => []
/-- `sm73DFAToTapeATM D` is a deterministic `TapeATM`. -/
theorem sm73DFAToTapeATM_isDet (D : SM73DFA Bool) : (sm73DFAToTapeATM D).IsDet := by
  refine ⟨fun q => ?_, fun q a _ => ?_⟩
  · cases q with
    | inl _ => simp [sm73DFAToTapeATM]
    | inr b => cases b <;> simp [sm73DFAToTapeATM]
  · cases q with
    | inl _ => cases a <;> simp [sm73DFAToTapeATM]
    | inr _ => simp [sm73DFAToTapeATM]
private theorem sm73DFAToTapeATM_halts_and_eval (D : SM73DFA Bool) (x : List Bool) :
    ∀ (k i : ℕ) (q : D.Q) (tape : List Unit),
      i ≤ x.length → x.length - i = k →
      ((sm73DFAToTapeATM D).toATM x).HaltsIn (k + 1) ⟨.inl q, i, 0, tape⟩ ∧
        ((sm73DFAToTapeATM D).toATM x).eval (k + 1) ⟨.inl q, i, 0, tape⟩ =
          D.accept (D.run q (x.drop i)) := by
  intro k
  induction k with
  | zero =>
    intro i q tape hi hsub
    have hieq : i = x.length := by omega
    subst hieq
    have hnext : ((sm73DFAToTapeATM D).toATM x).next ⟨.inl q, x.length, 0, tape⟩ =
        [⟨.inr (D.accept q), x.length, 0, writeAt () tape 0 ()⟩] := by
      simp [TapeATM.toATM, TapeATM.applyTr, sm73DFAToTapeATM, Dir.move]
    have hmode : ((sm73DFAToTapeATM D).toATM x).mode ⟨.inl q, x.length, 0, tape⟩ = .exist := rfl
    rw [List.drop_eq_nil_of_le le_rfl]; constructor
    · right; right; intro d hd; rw [hnext, List.mem_singleton] at hd; subst hd
      cases D.accept q <;> simp [ATM.HaltsIn, TapeATM.toATM, sm73DFAToTapeATM]
    · show (match ((sm73DFAToTapeATM D).toATM x).mode ⟨.inl q, x.length, 0, tape⟩ with
        | .acc => true | .rej => false
        | .exist => (((sm73DFAToTapeATM D).toATM x).next ⟨.inl q, x.length, 0, tape⟩).any
            (((sm73DFAToTapeATM D).toATM x).eval 0)
        | .univ => (((sm73DFAToTapeATM D).toATM x).next ⟨.inl q, x.length, 0, tape⟩).all
            (((sm73DFAToTapeATM D).toATM x).eval 0)) = D.accept (D.run q [])
      rw [hmode, hnext]; simp only [List.any_cons, List.any_nil, Bool.or_false, ATM.eval, TapeATM.toATM, SM73DFA.run]
      cases D.accept q <;> simp [sm73DFAToTapeATM]
  | succ k ih =>
    intro i q tape _ hsub
    have hilt : i < x.length := by omega
    have hsome : x[i]? = some x[i] := List.getElem?_eq_getElem hilt
    have hmin : min x.length (i + 1) = i + 1 := Nat.min_eq_right hilt
    have hnext : ((sm73DFAToTapeATM D).toATM x).next ⟨.inl q, i, 0, tape⟩ =
        [⟨.inl (D.step q x[i]), i + 1, 0, writeAt () tape 0 ()⟩] := by
      simp [TapeATM.toATM, TapeATM.applyTr, sm73DFAToTapeATM, Dir.move, hsome, hmin]
    have hmode : ((sm73DFAToTapeATM D).toATM x).mode ⟨.inl q, i, 0, tape⟩ = .exist := rfl
    obtain ⟨ihH, ihE⟩ := ih (i + 1) (D.step q x[i]) (writeAt () tape 0 ()) hilt (by omega)
    rw [List.drop_eq_getElem_cons hilt]; constructor
    · right; right; intro d hd; rw [hnext, List.mem_singleton] at hd; subst hd; exact ihH
    · simp only [ATM.eval, hmode, hnext, List.any_cons, List.any_nil, Bool.or_false, SM73DFA.run]; exact ihE
/-- Every reachable configuration of `sm73DFAToTapeATM D` uses at most `1` work-tape cell. -/
theorem sm73DFAToTapeATM_spaceBound (D : SM73DFA Bool) (x : List Bool) :
    ((sm73DFAToTapeATM D).toATM x).SpaceBound TCfg.size 1 (sm73DFAToTapeATM D).init := by
  have hinv : ∀ (n : ℕ) (c d : TCfg (D.Q ⊕ Bool) Unit),
      ((sm73DFAToTapeATM D).toATM x).Reach n c d →
      c.whead = 0 ∧ c.tape.length ≤ 1 → d.whead = 0 ∧ d.tape.length ≤ 1 := by
    intro n c d hreach
    induction hreach with
    | refl _ => exact id
    | @step c _ _ _ _ hd _ ih =>
      intro hc; apply ih; simp only [TapeATM.toATM, List.mem_map] at hd; obtain ⟨tr, htr, rfl⟩ := hd
      have hw : tr.2.2.2 = .stay := by
        cases hst : c.state with
        | inl q =>
          rw [hst] at htr
          cases hch : x[c.ihead]?
          · rw [hch] at htr; simp only [sm73DFAToTapeATM, List.mem_singleton] at htr; rw [htr]
          · rw [hch] at htr; simp only [sm73DFAToTapeATM, List.mem_singleton] at htr; rw [htr]
        | inr b => rw [hst] at htr; simp [sm73DFAToTapeATM] at htr
      simp only [TapeATM.applyTr, writeAt_length]
      exact ⟨by rw [hw, Dir.move, hc.1], by omega⟩
  intro n d hreach
  have hd := hinv n (sm73DFAToTapeATM D).init d hreach ⟨rfl, by simp [TapeATM.init]⟩
  simp only [TCfg.size, hd.1]; omega
/-- `sm73DFAToTapeATM D` decides `fun x => D.accept (D.run D.start x)` in linear time `n + 1` and constant work space
  `1`. -/
theorem sm73DFAToTapeATM_decides (D : SM73DFA Bool) :
    (sm73DFAToTapeATM D).DecidesInTime (fun n => n + 1) (fun x => D.accept (D.run D.start x)) ∧
    (sm73DFAToTapeATM D).DecidesInSpace (fun _ => 1) (fun x => D.accept (D.run D.start x)) := by
  have hT : (sm73DFAToTapeATM D).DecidesInTime (fun n => n + 1)
      (fun x => D.accept (D.run D.start x)) := fun x =>
    sm73DFAToTapeATM_halts_and_eval D x x.length 0 D.start [] (Nat.zero_le _) (Nat.sub_zero _)
  refine ⟨hT, fun x => ⟨⟨x.length + 1, (hT x).1⟩, sm73DFAToTapeATM_spaceBound D x, hT.accepts_iff x⟩⟩
private theorem sfRegexToDFA_eval_eq_sfMatches (e : SFRegex Bool) (x : List Bool) :
    (sfRegexToDFA e).accept ((sfRegexToDFA e).run (sfRegexToDFA e).start x) = sfMatches e x := by
  apply Bool.eq_iff_iff.mpr
  have h1 : (sfRegexToDFA e).accept ((sfRegexToDFA e).run (sfRegexToDFA e).start x) = true ↔
      x ∈ (sfRegexToDFA e).lang := Iff.rfl
  rw [h1, (sfRegexToDFA_spec e).1, sfMatches_iff]
/-- Every fixed binary star-free expression `e : SFRegex Bool` has word-membership problem `sfMatches e` in `DSPACE(1)
  ∩ DTIME(n + 1) ⊆ PSPACE ∩ NPSPACE ∩ APSPACE ∩ APTIME`. -/
theorem sfRegex_fixed_in_dspace_one_and_aptime (e : SFRegex Bool) : DSPACE (fun _ => 1) (sfMatches e) ∧
    DTIME (fun n => n + 1) (sfMatches e) ∧
    PSPACE (sfMatches e) ∧
    NPSPACE (sfMatches e) ∧
    APSPACE (sfMatches e) ∧
    APTIME (sfMatches e) := by
  have hfun : (fun x => (sfRegexToDFA e).accept ((sfRegexToDFA e).run (sfRegexToDFA e).start x)) =
      sfMatches e := funext (sfRegexToDFA_eval_eq_sfMatches e)
  obtain ⟨hdT, hdS⟩ := sm73DFAToTapeATM_decides (sfRegexToDFA e)
  have hDS : DSPACE (fun _ => 1) (sfMatches e) :=
    ⟨(sfRegexToDFA e).Q ⊕ Bool, Unit, inferInstance, inferInstance,
      sm73DFAToTapeATM (sfRegexToDFA e), sm73DFAToTapeATM_isDet _, hfun ▸ hdS⟩
  have hDT : DTIME (fun n => n + 1) (sfMatches e) :=
    ⟨(sfRegexToDFA e).Q ⊕ Bool, Unit, inferInstance, inferInstance,
      sm73DFAToTapeATM (sfRegexToDFA e), sm73DFAToTapeATM_isDet _, hfun ▸ hdT⟩
  have hPS : PSPACE (sfMatches e) := ⟨fun _ => 1, ⟨1, fun _ => by simp⟩, hDS⟩
  have hAP : APTIME (sfMatches e) := ⟨fun n => n + 1, ⟨1, fun _ => by simp⟩, dtime_subset_atime hDT⟩
  exact ⟨hDS, hDT, hPS, pspace_subset_npspace hPS,
    npspace_subset_apspace (pspace_subset_npspace hPS), hAP⟩
/-- **Bridge 1 (`sm73_vs_selfReduciblePSPACE_bridge`):** Contrasts the `PSPACE` regime — `2 ^ (2 * e.size)` subset-DFA
  compilation for plain `{∪, ·, *}` regular expressions alongside `TQBF` Bellman local self-reducibility and
  `bstarQBF` oracle collapse in `PNP.SelfReduciblePSPACE` — against Stockmeyer–Meyer's non-elementary space lower
  bound `SFRegexUniversalityLang ∉ InDSpace (tower k)` for complemented `{∪, ·, ¬}` expressions. -/
theorem sm73_vs_selfReduciblePSPACE_bridge : (∀ e : PlainRegex FiveSym,
      (∃ D : SM73DFA FiveSym, D.lang = e.lang ∧ Fintype.card D.Q ≤ 2 ^ (2 * e.size)) ∧
      (e.lang ≠ Set.univ ↔ ∃ w ∉ e.lang, w.length < 2 ^ (2 * e.size))) ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
    (∀ k : ℕ, ¬ InDSpace SFRegexUniversalityLang (fun n => tower k n)) :=
  ⟨plainRegex_dfa_and_nonuniv_witness,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
   sm73_sfregex_univ_not_in_dspace_tower⟩
/-- **Bridge 2 (`sm73_cks_fixed_vs_uniform_bridge`):** Formalizes the sharp data-vs-expression complexity dichotomy of
  star-free regular expressions against Chandra–Kozen–Stockmeyer (`APTIME = PSPACE`): every fixed `e : SFRegex Bool`
  has word membership in `DSPACE(1) ∩ DTIME(n + 1) ⊆ PSPACE ∩ APTIME`, whereas uniform star-free expression
  universality and equivalence escape `DSPACE(tower k)` and `DTIME(tower k)` for every fixed `k`. -/
theorem sm73_cks_fixed_vs_uniform_bridge : (∀ e : SFRegex Bool,
      DSPACE (fun _ => 1) (sfMatches e) ∧ DTIME (fun n => n + 1) (sfMatches e) ∧
      PSPACE (sfMatches e) ∧ APTIME (sfMatches e)) ∧
    (∀ k : ℕ,
      ¬ InDSpace SFRegexUniversalityLang (fun n => tower k n) ∧
      ¬ InDTime SFRegexUniversalityLang (fun n => tower k n) ∧
      ¬ InDSpace SFRegexEquivLang (fun n => tower k n) ∧
      ¬ InDTime SFRegexEquivLang (fun n => tower k n)) :=
  ⟨fun e =>
    let ⟨hdS, hdT, hpS, _, _, haT⟩ := sfRegex_fixed_in_dspace_one_and_aptime e
    ⟨hdS, hdT, hpS, haT⟩,
   fun k =>
    ⟨sm73_sfregex_univ_not_in_dspace_tower k,
     sm73_sfregex_univ_not_in_dtime_tower k,
     sm73_sfregex_equiv_not_in_dspace_tower k,
     sm73_sfregex_equiv_not_in_dtime_tower k⟩⟩
end CKSBridge
/-- **Bridge 3 (`sm73_vs_computablePeanoProof_bridge`):** Situates star-free regular expression universality between
  elementary decidability and first-order arithmetic: every `e : SFRegex FiveSym` compiles constructively to an
  `SM73DFA` of size `≤ tower (e.negDepth + 1) (2 * e.size)`, uniform `SFRegexUniversalityLang` requires non-elementary
  space/time `∉ DSPACE(tower k)` for all `k`, and proof checking in `Peano` (`Proof Peano`, `badCode`) remains
  primitive recursive in `PNP.ComputablePeanoProof`. -/
theorem sm73_vs_computablePeanoProof_bridge : (∀ e : SFRegex FiveSym, (sfRegexToDFA e).lang = e.lang ∧
      Fintype.card (sfRegexToDFA e).Q ≤ tower (e.negDepth + 1) (2 * e.size)) ∧
    (∀ k : ℕ, ¬ InDSpace SFRegexUniversalityLang (fun n => tower k n) ∧
      ¬ InDTime SFRegexUniversalityLang (fun n => tower k n)) ∧
    PrimrecPred (fun p : ℕ × ℕ =>
      FFL.FirstOrder.Arithmetic.Bootstrapping.Proof FFL.FirstOrder.Arithmetic.Peano p.1 p.2) ∧
    PrimrecPred PNP.FiniteObstruction.badCode :=
  ⟨sfRegexToDFA_spec,
   fun k => ⟨sm73_sfregex_univ_not_in_dspace_tower k, sm73_sfregex_univ_not_in_dtime_tower k⟩,
   PNP.ComputablePeanoProof.primrecPred_proof_peano,
   PNP.ComputablePeanoProof.primrecPred_badCode⟩
/-- **Bridge 4 (`sm73_vs_satTimeSpaceTradeoff_bridge`):** Contrasts polynomial-size `3-SAT → FinRegex` inequivalence
  (`O(|φ| · n)`) and unary Cook–Levin's quartic `O(T^4)` tableau encoding (`quartic_tseitin_tableau`,
  `indirect_diag_barrier_model`) against Stockmeyer–Meyer's polynomial-size star-free encoding
  `nonAcceptingCompRegexFive` of `tower (k' + 1) m`-space Turing machine computations. -/
theorem sm73_vs_satTimeSpaceTradeoff_bridge : (∀ (n : ℕ) (φ : List (Clause3 n)),
      (cnf3ToFinRegex n φ).size ≤ φ.length * (4 * n + 2) + 1 ∧
      (CNF3Sat n φ ↔ (cnf3ToFinRegex n φ).lang ≠ (anyBitPow n).lang)) ∧
    (∀ (M : SM73TM) (x : List Bool) (k' : ℕ),
      SFRegexUniversality (nonAcceptingCompRegexFive M x k') ↔
        ¬ M.acceptsInSpace x (tower (k' + 1) (max 1 x.length))
            (tower_pos (Nat.le_max_left 1 x.length))) ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : List Bool) (m T : ℕ),
      (PNP.SATCertificate.compileTableauWord p x m T).length ≤
        1630000 * (p.length + 1) ^ 4 * (T + x.length + m + 2) ^ 4) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun n φ =>
    let ⟨hs, _, hc, _⟩ := sm73_finite_regex_inequiv_np_complete n φ
    ⟨hs, hc⟩,
   nonAcceptingCompRegexFive_univ_iff,
   fun p x m T => (PNP.SATTimeSpaceTradeoff.quartic_tseitin_tableau p x m T).2.1,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩
/-- **Bridge 5 (`sm73_word_problems_grand_atlas_synthesis`):** Master capstone theorem uniting Stockmeyer and Meyer's
  (1973) non-elementary succinctness, exact `Tower(k)`-space computation reduction, infinitely-often space-hierarchy
  diagonalization (Flagship Theorem 1), 3-tier regular-expression word-problem complexity separation (Theorem 2),
  negation-depth `0` vs. unbounded sharpness, concrete `k = 0, 1, 2, 3` witnesses, fixed-expression `DSPACE(1) ⊆
  PSPACE ∩ APTIME` placement, and the choice-free constructive separations of `PNP.GrandBarrierSynthesis`. -/
theorem sm73_word_problems_grand_atlas_synthesis :
    -- (1) Flagship Theorem 1: Non-elementary space & time lower bounds + infinite violations:
    ((∀ (k : ℕ) (D : SM73TM), DecidesUnbounded D SFRegexUniversalityLang →
        ∀ N : ℕ, ∃ E : SFRegex FiveSym, N ≤ E.size ∧
          ∃ t : ℕ, tower k (encodeSFRegex E).length < (runUnbounded D (encodeSFRegex E) t).head) ∧
      (∀ k : ℕ,
        ¬ InDSpace SFRegexUniversalityLang (fun n => tower k n) ∧
        ¬ InDTime SFRegexUniversalityLang (fun n => tower k n) ∧
        ¬ InDSpace ERegExpEquivLang (fun n => tower k n) ∧
        ¬ InDTime ERegExpEquivLang (fun n => tower k n))) ∧
    -- (2) Theorem 2 & Sharp 3-Tier Separation (`FinRegex` NP, `PlainRegex` 2^(2n), `SFRegex` tower):
    ((∀ (n : ℕ) (φ : List (Clause3 n)),
        CNF3Sat n φ ↔ (cnf3ToFinRegex n φ).lang ≠ (anyBitPow n).lang) ∧
      (∀ e : PlainRegex FiveSym,
        e.lang ≠ Set.univ ↔ ∃ w ∉ e.lang, w.length < 2 ^ (2 * e.size)) ∧
      (∀ e : SFRegex FiveSym,
        (sfRegexToDFA e).lang = e.lang ∧
        Fintype.card (sfRegexToDFA e).Q ≤ tower (e.negDepth + 1) (2 * e.size))) ∧
    -- (3) Concrete verified witnesses (`k = 0, 1, 2, 3` tower/yardstick & 3-SAT gadget):
    (tower 0 2 = 2 ∧ tower 1 2 = 4 ∧ tower 2 2 = 16 ∧ tower 3 2 = 65536 ∧
      CNF3Sat 2 witnessSatCNF ∧ ¬ CNF3Sat 1 witnessUnsatCNF) ∧
    -- (4) Cross-module `CKS`, `SelfReduciblePSPACE`, `SATTimeSpaceTradeoff`, `Peano`, & `GrandBarrier`:
    ((∀ e : SFRegex Bool,
        PNP.CKSAlternatingTMCore.DSPACE (fun _ => 1) (sfMatches e) ∧
        PNP.CKSAPTimeEqPSPACETheorem.PSPACE (sfMatches e) ∧
        PNP.CKSAPTimeEqPSPACETheorem.APTIME (sfMatches e)) ∧
      ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      PNP.SelfReduciblePSPACE.QBFCollapsingOracle PNP.SelfReduciblePSPACE.bstarQBF ∧
      PrimrecPred PNP.FiniteObstruction.badCode) :=
  ⟨⟨fun k D hD N =>
      let ⟨E, hN, t, ht⟩ := sm73_sfregex_univ_infinitely_many_space_violations (k + 1) N D hD
      ⟨E, hN, t, lt_of_lt_of_le (tower_lt_succ k _) (le_trans (Nat.le_max_right 1 _) ht)⟩,
    fun k =>
      ⟨sm73_sfregex_univ_not_in_dspace_tower k,
       sm73_sfregex_univ_not_in_dtime_tower k,
       sm73_eregexp_equiv_not_in_dspace_tower k,
       sm73_eregexp_equiv_not_in_dtime_tower k⟩⟩,
   ⟨fun n φ => (sm73_finite_regex_inequiv_np_complete n φ).2.2.1,
    fun e => (plainRegex_dfa_and_nonuniv_witness e).2,
    sfRegexToDFA_spec⟩,
   ⟨sm73_tower_and_yardstick_witnesses_0123.1,
    sm73_tower_and_yardstick_witnesses_0123.2.1,
    sm73_tower_and_yardstick_witnesses_0123.2.2.1,
    sm73_tower_and_yardstick_witnesses_0123.2.2.2.1,
    sm73_cnf3_finRegex_gadget_witnesses.2.2.2.1,
    sm73_cnf3_finRegex_gadget_witnesses.2.2.2.2.2.2.2.1⟩,
   ⟨fun e =>
      let ⟨hdS, _, hpS, _, _, haT⟩ := sfRegex_fixed_in_dspace_one_and_aptime e
      ⟨hdS, hpS, haT⟩,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
    PNP.SelfReduciblePSPACE.bstarQBF_collapsing,
    PNP.ComputablePeanoProof.primrecPred_badCode⟩⟩

end PNP.WordProblemsStockmeyerMeyer73Atlas
