/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Basic
import PNP.Knuth65LRGrammarAndHandleCore
import PNP.Knuth65ViablePrefixAndShiftReduceCore
import PNP.Knuth65LRkDPDAHelpers

/-!
# Knuth (1965) LR(k) = DCFL Equivalence, Hierarchy Collapse, and Sharpness

This module establishes the three flagship theorems of Donald E. Knuth's landmark 1965 paper
*"On the translation of languages from left to right"* (*Information and Control* 8(6):607–639,
`doi:10.1016/s0019-9958(65)90426-2`):

1. **Constructive `LR(k)` Decidability and Linear-Time Parsing
   (`knuth65_lrk_decidable_membership_and_test`):** For every finite alphabet `T`, grammar `G`,
   and lookahead width `k : ℕ`, `decideIsLRk G k = true ↔ IsLRk G k` (specializing to
   `decideIsLR0` and `decideIsLR1`), and every `LR(k)` grammar is parsed in `O(|w|)` deterministic
   shift-reduce steps by `runLRkParser`.
2. **Exact Equivalence `LR(1) = DCFL` and Hierarchy Collapse `LR(k) = LR(1)` for `k ≥ 1`
   (`knuth65_lr1_eq_dcfl`, `knuth65_lrk_collapse`):** Combining `dcfl_subset_lr1` (from
   `PNP.Knuth65LRkDPDAHelpers`) with the constructive compilation of every `LR(k)` shift-reduce
   parser (`k : ℕ`) into a language-equivalent normalized `KnuthDPDA` (`lrkToDPDA`, proving
   `lrk_subset_dcfl`).
3. **Hierarchy Sharpness and Concrete Witnesses (`knuth65_hierarchy_sharpness_and_witnesses`):**
   - `LR(0) ⊊ LR(1)` and non-closure of `LR(0)` under finite union via `{a, aa}`;
   - `LR(k) ⊊ CFL` via the ambiguous expression grammar `S → S + S | a`;
   - Concrete `LR(1)` grammars and verified shift-reduce parse traces for `Dyck_1`
     (`S → ( S ) S | ε`) and left-recursive arithmetic expressions (`E → E + T | T, T → a`).
-/

namespace PNP.Knuth65LRkDPDAEquivalenceTheorem

open PNP.Knuth65LRGrammarAndHandleCore
open PNP.Knuth65ViablePrefixAndShiftReduceCore
open PNP.Knuth65LRkDPDAHelpers

/-! ## Section 1: Constructive LR(k) Decidability and Linear-Time Parsing -/

/-- **Flagship Theorem 1 (`knuth65_lrk_decidable_membership_and_test`):**
For every grammar `G` over a finite terminal alphabet `T` and every fixed lookahead width `k : ℕ`:
1. `decideIsLRk G k` constructively decides whether `G` is `LR(k)` (with `decideIsLR0` and
   `decideIsLR1` as `k = 0, 1` specializations).
2. Whenever `decideIsLRk G k = true`, `runLRkParser G k` decides `language G` in at most
   `lrParserBudget G w` deterministic shift-reduce steps (linear in `|w|`) and outputs the exact
   rightmost derivation rule sequence. -/
theorem knuth65_lrk_decidable_membership_and_test {N T : Type} [DecidableEq N] [Fintype T]
    [DecidableEq T] (G : LRGrammar N T) (k : ℕ) :
    (decideIsLRk G k = true ↔ IsLRk G k) ∧
    (decideIsLR0 G = true ↔ IsLR0 G) ∧
    (decideIsLR1 G = true ↔ IsLR1 G) ∧
    (decideIsLRk G k = true →
      (∀ w : List T, (runLRkParser G k w).isSome ↔ w ∈ language G) ∧
      (∀ w tr, runLRkParser G k w = some tr →
        ∃ steps : List (RMStep N T),
          ValidRMTrace G steps [Sym.nt G.start] (ofTerminals w) ∧
          steps.map RMStep.rule = tr.map (fun i => G.prods[i]))) := by
  refine ⟨(isLRk_iff_lrkConflictFree G k).symm, decideIsLR0_iff G, decideIsLR1_iff G, fun h => ?_⟩
  exact knuth65_lr_parser_correct_and_linear G k ((isLRk_iff_lrkConflictFree G k).mpr h)


/-! ## Section 4: Compiling `LR(k)` Shift-Reduce Parsers to `KnuthDPDA` (`LR(k) ⊆ DCFL`) -/

section LRkToDPDA

variable {N T : Type} [DecidableEq N] [Fintype T] [DecidableEq T]

local instance instDecEqLookaheadLocal {k : ℕ} : DecidableEq (Lookahead k T) :=
  fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm

/-- Stack alphabet of `lrkToDPDA`: canonical `LR(k)` item-set states. -/
abbrev LRkState (G : LRGrammar N T) (k : ℕ) : Type := Finset (LRkItem G k)

/-- Bounded consecutive `ε`-reduction counter for `lrkToDPDA` acyclicity. -/
abbrev LRkStreak (G : LRGrammar N T) (k : ℕ) : Type :=
  Fin (Fintype.card (LRkState G k) + 1)

/-- Bounded remaining-pop counter for multi-symbol reductions in `lrkToDPDA`. -/
abbrev LRkRem (G : LRGrammar N T) : Type := Fin (maxRhsLen G + 1)

/-- Phase-1 control state of `lrkToDPDA`: `ready (buf, streak)`, `pop (buf, idx, rem)`, or
`push (buf, idx)`. -/
abbrev LRkQ1 (G : LRGrammar N T) (k : ℕ) : Type :=
  (Lookahead k T × LRkStreak G k) ⊕
  (Lookahead k T × Fin G.prods.length × LRkRem G) ⊕
  (Lookahead k T × Fin G.prods.length)

/-- Phase-2 control state of `lrkToDPDA`: `drain` (accepting), `ready`, `pop`, or `push`. -/
abbrev LRkQ2 (G : LRGrammar N T) (k : ℕ) : Type := Unit ⊕ LRkQ1 G k

private abbrev p1Ready {G : LRGrammar N T} {k : ℕ}
    (buf : Lookahead k T) (s : LRkStreak G k) : LRkQ1 G k := .inl (buf, s)

private abbrev p1Pop {G : LRGrammar N T} {k : ℕ}
    (buf : Lookahead k T) (i : Fin G.prods.length) (r : LRkRem G) : LRkQ1 G k :=
  .inr (.inl (buf, i, r))

private abbrev p1Push {G : LRGrammar N T} {k : ℕ}
    (buf : Lookahead k T) (i : Fin G.prods.length) : LRkQ1 G k :=
  .inr (.inr (buf, i))

private abbrev p2Drain {G : LRGrammar N T} {k : ℕ} : LRkQ2 G k := .inl ()

private abbrev p2Ready {G : LRGrammar N T} {k : ℕ}
    (buf : Lookahead k T) (s : LRkStreak G k) : LRkQ2 G k := .inr (.inl (buf, s))

private abbrev p2Pop {G : LRGrammar N T} {k : ℕ}
    (buf : Lookahead k T) (i : Fin G.prods.length) (r : LRkRem G) : LRkQ2 G k :=
  .inr (.inr (.inl (buf, i, r)))

private abbrev p2Push {G : LRGrammar N T} {k : ℕ}
    (buf : Lookahead k T) (i : Fin G.prods.length) : LRkQ2 G k :=
  .inr (.inr (.inr (buf, i)))

private def zeroStreak (G : LRGrammar N T) (k : ℕ) : LRkStreak G k :=
  ⟨0, Nat.succ_pos _⟩

private def snocBuf {k : ℕ} (buf : Lookahead k T) (a : T) (h : buf.val.length < k) :
    Lookahead k T :=
  ⟨buf.val ++ [a], by simp; omega⟩

private def findComplete (G : LRGrammar N T) (k : ℕ) (q : LRkState G k)
    (buf : Lookahead k T) : Option (Fin G.prods.length) :=
  (List.finRange G.prods.length).find?
    (fun i => decide (lrkCompleteItem G k i buf ∈ q))

omit [DecidableEq N] [Fintype T] [DecidableEq T] in
private theorem rhs_le_maxRhsLen_local (G : LRGrammar N T) (i : Fin G.prods.length) :
    (G.prods[i]).rhs.length ≤ maxRhsLen G := by
  have hfold : ∀ (l : List (ProdRule N T)) (a : ℕ),
      a ≤ l.foldl (fun acc p => max acc p.rhs.length) a := by
    intro l; induction l with
    | nil => intro a; exact Nat.le_refl a
    | cons x xs ihx => intro a; exact Nat.le_trans (Nat.le_max_left a x.rhs.length) (ihx _)
  have hgen : ∀ (ps : List (ProdRule N T)) (a : ℕ) (r : ProdRule N T),
      r ∈ ps → r.rhs.length ≤ ps.foldl (fun acc p => max acc p.rhs.length) a := by
    intro ps; induction ps with
    | nil => intro _ _ hr; cases hr
    | cons x xs ih =>
        intro a r hr
        simp only [List.foldl_cons, List.mem_cons] at hr ⊢
        rcases hr with rfl | htail
        · exact Nat.le_trans (Nat.le_max_right a r.rhs.length) (hfold xs _)
        · exact ih _ r htail
  exact hgen G.prods 1 G.prods[i] (List.getElem_mem i.isLt)

/-- Phase-1 transition table of `lrkToDPDA G k`. -/
def lrkStep1 (G : LRGrammar N T) (k : ℕ) (s : LRkQ1 G k) (q : LRkState G k) :
    Step1 (LRkQ1 G k) (LRkQ2 G k) (LRkState G k) T :=
  match s with
  | .inl (buf, streak) =>
      if hlt : buf.val.length < k then
        .read
          (fun a => .push1 (p1Ready (snocBuf buf a hlt) (zeroStreak G k)) q)
          (.push1 (p2Ready buf (zeroStreak G k)) q)
      else
        match findComplete G k q buf with
        | some idx =>
            let m := (G.prods[idx]).rhs.length
            if m = 0 then
              if hs : streak.val < Fintype.card (LRkState G k) then
                .epsPush2 (p1Ready buf ⟨streak.val + 1, by omega⟩)
                  (gotoK G k q (.nt (some (G.prods[idx]).lhs))) q
              else .reject
            else if m = 1 then .epsPop (p1Push buf idx)
            else
              .epsPop (p1Pop buf idx ⟨m - 2, by have := rhs_le_maxRhsLen_local G idx; omega⟩)
        | none =>
            match buf with
            | ⟨[], _⟩ =>
                .read
                  (fun a =>
                    let q' := gotoK G k q (.tm a)
                    if q'.Nonempty then
                      .push2 (p1Ready (emptyLookahead k) (zeroStreak G k)) q' q
                    else .reject)
                  (.push1 (p2Ready (emptyLookahead k) (zeroStreak G k)) q)
            | ⟨a :: rest, hlen⟩ =>
                let q' := gotoK G k q (.tm a)
                if q'.Nonempty then
                  .epsPush2 (p1Ready ⟨rest, by simp at hlen; omega⟩ (zeroStreak G k)) q' q
                else .reject
  | .inr (.inl (buf, idx, rem)) =>
      if rem.val = 0 then .epsPop (p1Push buf idx)
      else .epsPop (p1Pop buf idx ⟨rem.val - 1, by omega⟩)
  | .inr (.inr (buf, idx)) =>
      .epsPush2 (p1Ready buf (zeroStreak G k))
        (gotoK G k q (.nt (some (G.prods[idx]).lhs))) q

/-- Phase-2 transition table of `lrkToDPDA G k`. -/
def lrkStep2 (G : LRGrammar N T) (k : ℕ) (s : LRkQ2 G k) (q : LRkState G k) :
    Step2 (LRkQ2 G k) (LRkState G k) :=
  match s with
  | .inl () => .epsPop p2Drain
  | .inr (.inl (buf, streak)) =>
      if lrkAcceptItem G k ∈ q ∧ buf.val = [] then .epsPop p2Drain
      else
        match findComplete G k q buf with
        | some idx =>
            let m := (G.prods[idx]).rhs.length
            if m = 0 then
              if hs : streak.val < Fintype.card (LRkState G k) then
                .epsPush2 (p2Ready buf ⟨streak.val + 1, by omega⟩)
                  (gotoK G k q (.nt (some (G.prods[idx]).lhs))) q
              else .reject
            else if m = 1 then .epsPop (p2Push buf idx)
            else
              .epsPop (p2Pop buf idx ⟨m - 2, by have := rhs_le_maxRhsLen_local G idx; omega⟩)
        | none =>
            match buf with
            | ⟨[], _⟩ => .reject
            | ⟨a :: rest, hlen⟩ =>
                let q' := gotoK G k q (.tm a)
                if q'.Nonempty then
                  .epsPush2 (p2Ready ⟨rest, by simp at hlen; omega⟩ (zeroStreak G k)) q' q
                else .reject
  | .inr (.inr (.inl (buf, idx, rem))) =>
      if rem.val = 0 then .epsPop (p2Push buf idx)
      else .epsPop (p2Pop buf idx ⟨rem.val - 1, by omega⟩)
  | .inr (.inr (.inr (buf, idx))) =>
      .epsPush2 (p2Ready buf (zeroStreak G k))
        (gotoK G k q (.nt (some (G.prods[idx]).lhs))) q

/-- Acyclicity rank function for `lrkToDPDA G k`. -/
def lrkRank (G : LRGrammar N T) (k : ℕ) : LRkQ1 G k ⊕ LRkQ2 G k → ℕ
  | .inl s1 =>
      let C := Fintype.card (LRkState G k)
      let B := (k + 1) * (C + 3)
      match s1 with
      | .inl (buf, streak) => B + if buf.val.length < k then 0 else C + 1 - streak.val
      | .inr (.inl _) => B
      | .inr (.inr _) => B + (C + 2)
  | .inr s2 =>
      let C := Fintype.card (LRkState G k)
      match s2 with
      | .inl () => 0
      | .inr (.inl (buf, streak)) => buf.val.length * (C + 3) + (C + 1 - streak.val)
      | .inr (.inr (.inl _)) => 0
      | .inr (.inr (.inr (buf, _))) => buf.val.length * (C + 3) + (C + 2)

/-- Knuth's canonical `LR(k)` shift-reduce parser compiled into a normalized `KnuthDPDA`. -/
def lrkToDPDA (G : LRGrammar N T) (k : ℕ) : KnuthDPDA T where
  Q1 := LRkQ1 G k
  Q2 := LRkQ2 G k
  Γ := LRkState G k
  instFinQ1 := inferInstance
  instDecQ1 := inferInstance
  instFinQ2 := inferInstance
  instDecQ2 := fun x y => by
    cases x with
    | inl a => cases y with | inl b => exact isTrue (by cases a; cases b; rfl) | inr _ => exact isFalse (by simp)
    | inr a => cases y with | inl _ => exact isFalse (by simp) | inr b => exact decidable_of_iff (a = b) (by simp)
  instFinΓ := inferInstance
  instDecΓ := inferInstance
  q0 := p1Ready (emptyLookahead k) (zeroStreak G k)
  Z0 := lrkStartState G k
  qAcc := p2Drain
  step1 := lrkStep1 G k
  step2 := lrkStep2 G k
  rank := lrkRank G k
  rank_epsPush1 := by
    intro p X q Y h
    rcases p with ⟨⟨bval, hbl⟩, streak⟩ | ⟨buf, idx, rem⟩ | ⟨buf, idx⟩ <;>
      dsimp only [lrkStep1] at h
    · by_cases hlt : bval.length < k
      · simp only [hlt, ↓reduceDIte] at h; cases h
      · simp only [hlt, ↓reduceDIte] at h
        cases hfind : findComplete G k X ⟨bval, hbl⟩ with
        | some idx => rw [hfind] at h; dsimp only at h; split_ifs at h
        | none =>
            rw [hfind] at h; dsimp only at h
            cases bval with
            | nil => cases h
            | cons a rest => dsimp only at h; split_ifs at h
    · split_ifs at h
    · cases h
  rank_epsPush2 := by
    intro p X q Y Z h
    rcases p with ⟨⟨bval, hbl⟩, streak⟩ | ⟨buf, idx, rem⟩ | ⟨buf, idx⟩ <;>
      dsimp only [lrkStep1] at h
    · by_cases hlt : bval.length < k
      · simp only [hlt, ↓reduceDIte] at h; cases h
      · simp only [hlt, ↓reduceDIte] at h
        cases hfind : findComplete G k X ⟨bval, hbl⟩ with
        | some idx =>
            rw [hfind] at h; dsimp only at h
            by_cases hm0 : (G.prods[idx]).rhs.length = 0
            · simp only [hm0, ↓reduceIte] at h
              by_cases hs : streak.val < Fintype.card (LRkState G k)
              · simp only [hs, ↓reduceDIte, Step1.epsPush2.injEq] at h
                rcases h with ⟨rfl, _, _⟩
                simp only [lrkRank, hlt, ↓reduceIte]
                have := streak.isLt; omega
              · simp only [hs, ↓reduceDIte] at h; cases h
            · simp only [hm0, ↓reduceIte] at h; split_ifs at h
        | none =>
            rw [hfind] at h; dsimp only at h
            cases bval with
            | nil => cases h
            | cons a rest =>
                dsimp only at h; split_ifs at h
                simp only [Step1.epsPush2.injEq] at h
                rcases h with ⟨rfl, _, _⟩
                have hrest_lt : rest.length < k := by simp at hbl hlt; omega
                simp only [lrkRank, hlt, hrest_lt, ↓reduceIte]
                have := streak.isLt; omega
    · split_ifs at h
    · simp only [Step1.epsPush2.injEq] at h
      rcases h with ⟨rfl, _, _⟩
      simp only [lrkRank, zeroStreak]; split_ifs <;> omega
  rank_endPush1 := by
    intro p X onTerm onEnd q Y h1 h2
    rcases p with ⟨⟨bval, hbl⟩, streak⟩ | ⟨buf, idx, rem⟩ | ⟨buf, idx⟩ <;>
      dsimp only [lrkStep1] at h1
    · by_cases hlt : bval.length < k
      · simp only [hlt, ↓reduceDIte, Step1.read.injEq] at h1
        rw [← h1.2] at h2; simp only [PushOp.push1.injEq] at h2
        rcases h2 with ⟨rfl, _⟩
        simp only [lrkRank, zeroStreak]
        have hmul := Nat.mul_le_mul_right (Fintype.card (LRkState G k) + 3) hbl
        have hmul2 : (k + 1) * (Fintype.card (LRkState G k) + 3) =
            k * (Fintype.card (LRkState G k) + 3) + (Fintype.card (LRkState G k) + 3) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · simp only [hlt, ↓reduceDIte] at h1
        cases hfind : findComplete G k X ⟨bval, hbl⟩ with
        | some idx => rw [hfind] at h1; dsimp only at h1; split_ifs at h1
        | none =>
            rw [hfind] at h1; dsimp only at h1
            cases bval with
            | cons a rest => dsimp only at h1; split_ifs at h1
            | nil =>
                simp only [Step1.read.injEq] at h1
                rw [← h1.2] at h2; simp only [PushOp.push1.injEq] at h2
                rcases h2 with ⟨rfl, _⟩
                have hk0 : k = 0 := by simp at hlt; omega
                subst hk0
                simp only [lrkRank, zeroStreak, emptyLookahead, List.length_nil]
                omega
    · split_ifs at h1
    · cases h1
  rank_endPush2 := by
    intro p X onTerm onEnd q Y Z h1 h2
    rcases p with ⟨⟨bval, hbl⟩, streak⟩ | ⟨buf, idx, rem⟩ | ⟨buf, idx⟩ <;>
      dsimp only [lrkStep1] at h1
    · by_cases hlt : bval.length < k
      · simp only [hlt, ↓reduceDIte, Step1.read.injEq] at h1; rw [← h1.2] at h2; cases h2
      · simp only [hlt, ↓reduceDIte] at h1
        cases hfind : findComplete G k X ⟨bval, hbl⟩ with
        | some idx => rw [hfind] at h1; dsimp only at h1; split_ifs at h1
        | none =>
            rw [hfind] at h1; dsimp only at h1
            cases bval with
            | cons a rest => dsimp only at h1; split_ifs at h1
            | nil => simp only [Step1.read.injEq] at h1; rw [← h1.2] at h2; cases h2
    · split_ifs at h1
    · cases h1
  rank_p2Push1 := by
    intro p X q Y h
    rcases p with ⟨⟩ | ⟨⟨bval, hbl⟩, streak⟩ | ⟨buf, idx, rem⟩ | ⟨buf, idx⟩ <;>
      dsimp only [lrkStep2] at h
    · cases h
    · by_cases hacc : lrkAcceptItem G k ∈ X ∧ bval = []
      · simp [hacc] at h
      · simp only [hacc, ↓reduceIte] at h
        cases hfind : findComplete G k X ⟨bval, hbl⟩ with
        | some idx => rw [hfind] at h; dsimp only at h; split_ifs at h
        | none =>
            rw [hfind] at h; dsimp only at h
            cases bval with
            | nil => cases h
            | cons a rest => dsimp only at h; split_ifs at h
    · split_ifs at h
    · cases h
  rank_p2Push2 := by
    intro p X q Y Z h
    rcases p with ⟨⟩ | ⟨⟨bval, hbl⟩, streak⟩ | ⟨buf, idx, rem⟩ | ⟨buf, idx⟩ <;>
      dsimp only [lrkStep2] at h
    · cases h
    · by_cases hacc : lrkAcceptItem G k ∈ X ∧ bval = []
      · simp [hacc] at h
      · simp only [hacc, ↓reduceIte] at h
        cases hfind : findComplete G k X ⟨bval, hbl⟩ with
        | some idx =>
            rw [hfind] at h; dsimp only at h
            by_cases hm0 : (G.prods[idx]).rhs.length = 0
            · simp only [hm0, ↓reduceIte] at h
              by_cases hs : streak.val < Fintype.card (LRkState G k)
              · simp only [hs, ↓reduceDIte, Step2.epsPush2.injEq] at h
                rcases h with ⟨rfl, _, _⟩
                simp only [lrkRank]; have := streak.isLt; omega
              · simp only [hs, ↓reduceDIte] at h; cases h
            · simp only [hm0, ↓reduceIte] at h; split_ifs at h
        | none =>
            rw [hfind] at h; dsimp only at h
            cases bval with
            | nil => cases h
            | cons a rest =>
                dsimp only at h; split_ifs at h
                simp only [Step2.epsPush2.injEq] at h
                rcases h with ⟨rfl, _, _⟩
                simp only [lrkRank, zeroStreak, List.length_cons]
                have := streak.isLt
                have hmul : (rest.length + 1) * (Fintype.card (LRkState G k) + 3) =
                    rest.length * (Fintype.card (LRkState G k) + 3) +
                      (Fintype.card (LRkState G k) + 3) := by rw [Nat.add_mul, Nat.one_mul]
                omega
    · split_ifs at h
    · simp only [Step2.epsPush2.injEq] at h
      rcases h with ⟨rfl, _, _⟩; simp only [lrkRank, zeroStreak]; omega

/-- Projection from an `SRConfig` stack to the `lrkToDPDA` pushdown stack. -/
def srStackToDPDA {G : LRGrammar N T} {k : ℕ}
    (stk : List (Sym (Option N) T × LRkState G k)) : List (LRkState G k) :=
  stk.map Prod.snd ++ [lrkStartState G k]

private abbrev mkReady (G : LRGrammar N T) (k : ℕ) (isP2 : Bool)
    (buf : Lookahead k T) (s : LRkStreak G k) : (lrkToDPDA G k).State :=
  if isP2 then .inr (p2Ready buf s) else .inl (p1Ready buf s)

private abbrev mkPop (G : LRGrammar N T) (k : ℕ) (isP2 : Bool)
    (buf : Lookahead k T) (idx : Fin G.prods.length) (rem : LRkRem G) : (lrkToDPDA G k).State :=
  if isP2 then .inr (p2Pop buf idx rem) else .inl (p1Pop buf idx rem)

private abbrev mkPush (G : LRGrammar N T) (k : ℕ) (isP2 : Bool)
    (buf : Lookahead k T) (idx : Fin G.prods.length) : (lrkToDPDA G k).State :=
  if isP2 then .inr (p2Push buf idx) else .inl (p1Push buf idx)

private theorem srStackToDPDA_head {G : LRGrammar N T} {k : ℕ} (cfg : SRConfig G k) :
    ∃ tl, srStackToDPDA cfg.stack = cfg.topState :: tl := by
  cases h : cfg.stack with
  | nil => exact ⟨[], by simp [srStackToDPDA, SRConfig.topState, h]⟩
  | cons hd tl =>
      rcases hd with ⟨_, q⟩
      exact ⟨tl.map Prod.snd ++ [lrkStartState G k], by simp [srStackToDPDA, SRConfig.topState, h]⟩

private theorem lrkToDPDA_drain_steps (G : LRGrammar N T) (k : ℕ) :
    ∀ (stk : List (LRkState G k)),
      (lrkToDPDA G k).runSteps stk.length ⟨.inr p2Drain, stk, []⟩ =
        some (lrkToDPDA G k).acceptCfg := by
  intro stk; induction stk with
  | nil => rfl
  | cons q rest ih =>
      simp only [List.length_cons, KnuthDPDA.runSteps, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep2]
      exact ih

private theorem lrkToDPDA_pop_steps (G : LRGrammar N T) (k : ℕ) (isP2 : Bool)
    (buf : Lookahead k T) (idx : Fin G.prods.length) (inp : List T)
    (hp2 : isP2 = true → inp = []) :
    ∀ (r : ℕ) (hr : r < maxRhsLen G + 1) (stk : List (LRkState G k)) (hlen : r + 1 < stk.length),
      (lrkToDPDA G k).runSteps (r + 2) ⟨mkPop G k isP2 buf idx ⟨r, hr⟩, stk, inp⟩ =
        some ⟨mkReady G k isP2 buf (zeroStreak G k),
          gotoK G k (stk[r + 1]'hlen) (.nt (some (G.prods[idx]).lhs)) :: stk.drop (r + 1),
          inp⟩ := by
  intro r; induction r with
  | zero =>
      intro hr stk hlen
      cases stk with
      | nil => simp at hlen
      | cons a rest =>
          cases rest with
          | nil => simp at hlen
          | cons b rest' =>
              cases isP2 with
              | false => simp [mkPop, mkReady, KnuthDPDA.runSteps, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1]
              | true =>
                  have h0 := hp2 rfl; subst h0
                  simp [mkPop, mkReady, KnuthDPDA.runSteps, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep2]
  | succ r' ih =>
      intro hr stk hlen
      cases stk with
      | nil => simp at hlen
      | cons a rest =>
          have hstep : (lrkToDPDA G k).stepCfg
              ⟨mkPop G k isP2 buf idx ⟨r' + 1, hr⟩, a :: rest, inp⟩ =
              some ⟨mkPop G k isP2 buf idx ⟨r', by omega⟩, rest, inp⟩ := by
            cases isP2 with
            | false => simp [mkPop, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1]
            | true =>
                have h0 := hp2 rfl; subst h0
                simp [mkPop, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep2]
          rw [show r' + 1 + 2 = (r' + 2) + 1 by omega, KnuthDPDA.runSteps]
          erw [hstep]
          have hlen' : r' + 1 < rest.length := by simp at hlen; omega
          have hih := ih (by omega) rest hlen'
          change (lrkToDPDA G k).runSteps (r' + 2)
              ⟨mkPop G k isP2 buf idx ⟨r', by omega⟩, rest, inp⟩ =
            some ⟨mkReady G k isP2 buf (zeroStreak G k),
              gotoK G k (rest[r' + 1]'hlen') (.nt (some (G.prods[idx]).lhs)) :: rest.drop (r' + 1),
              inp⟩
          exact hih

private theorem lrkToDPDA_pop_inv (G : LRGrammar N T) (k : ℕ) (isP2 : Bool)
    (buf : Lookahead k T) (idx : Fin G.prods.length) (inp : List T)
    (hp2 : isP2 = true → inp = []) :
    ∀ (r : ℕ) (hr : r < maxRhsLen G + 1) (n : ℕ) (stk : List (LRkState G k))
      (hlen : r + 1 < stk.length),
      (lrkToDPDA G k).runSteps n ⟨mkPop G k isP2 buf idx ⟨r, hr⟩, stk, inp⟩ =
        some (lrkToDPDA G k).acceptCfg →
      ∃ n' < n,
        (lrkToDPDA G k).runSteps n'
          ⟨mkReady G k isP2 buf (zeroStreak G k),
            gotoK G k (stk[r + 1]'hlen) (.nt (some (G.prods[idx]).lhs)) :: stk.drop (r + 1),
            inp⟩ = some (lrkToDPDA G k).acceptCfg := by
  intro r; induction r with
  | zero =>
      intro hr n stk hlen hrun
      cases stk with
      | nil => simp at hlen
      | cons a rest =>
          cases rest with
          | nil => simp at hlen
          | cons b rest' =>
              cases n with
              | zero =>
                  cases isP2 <;>
                    simp [mkPop, p1Pop, p2Pop, p2Drain, lrkToDPDA, KnuthDPDA.runSteps, KnuthDPDA.acceptCfg] at hrun
              | succ n1 =>
                  cases n1 with
                  | zero =>
                      cases isP2 with
                      | false =>
                          simp [mkPop, p1Pop, p1Push, p2Drain, KnuthDPDA.runSteps, KnuthDPDA.stepCfg,
                            lrkToDPDA, lrkStep1, KnuthDPDA.acceptCfg] at hrun
                      | true =>
                          have h0 := hp2 rfl; subst h0
                          simp [mkPop, p2Pop, p2Push, p2Drain, KnuthDPDA.runSteps, KnuthDPDA.stepCfg,
                            lrkToDPDA, lrkStep2, KnuthDPDA.acceptCfg] at hrun
                  | succ n2 =>
                      cases isP2 with
                      | false =>
                          simp only [mkPop, Bool.false_eq_true, ↓reduceIte, KnuthDPDA.runSteps,
                            KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1] at hrun
                          exact ⟨n2, by omega, hrun⟩
                      | true =>
                          have h0 := hp2 rfl; subst h0
                          simp only [mkPop, ↓reduceIte, KnuthDPDA.runSteps, KnuthDPDA.stepCfg,
                            lrkToDPDA, lrkStep2] at hrun
                          exact ⟨n2, by omega, hrun⟩
  | succ r' ih =>
      intro hr n stk hlen hrun
      cases stk with
      | nil => simp at hlen
      | cons a rest =>
          cases n with
          | zero =>
              cases isP2 <;>
                simp [mkPop, p1Pop, p2Pop, p2Drain, lrkToDPDA, KnuthDPDA.runSteps, KnuthDPDA.acceptCfg] at hrun
          | succ n1 =>
              have hstep : (lrkToDPDA G k).stepCfg
                  ⟨mkPop G k isP2 buf idx ⟨r' + 1, hr⟩, a :: rest, inp⟩ =
                  some ⟨mkPop G k isP2 buf idx ⟨r', by omega⟩, rest, inp⟩ := by
                cases isP2 with
                | false => simp [mkPop, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1]
                | true =>
                    have h0 := hp2 rfl; subst h0
                    simp [mkPop, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep2]
              rw [KnuthDPDA.runSteps] at hrun
              erw [hstep] at hrun
              have hlen' : r' + 1 < rest.length := by simp at hlen; omega
              rcases ih (by omega) n1 rest hlen' hrun with ⟨n', hlt, hrun'⟩
              refine ⟨n', by omega, ?_⟩
              change (lrkToDPDA G k).runSteps n'
                  ⟨mkReady G k isP2 buf (zeroStreak G k),
                    gotoK G k (rest[r' + 1]'hlen') (.nt (some (G.prods[idx]).lhs)) :: rest.drop (r' + 1),
                    inp⟩ = some (lrkToDPDA G k).acceptCfg
              exact hrun'

omit [DecidableEq N] [Fintype T] [DecidableEq T] in
private theorem toLookahead_append_of_len_eq {k : ℕ} (buf : Lookahead k T) (rest : List T)
    (hlen : buf.val.length = k) : toLookahead k (buf.val ++ rest) = buf := by
  apply Subtype.ext; change firstK k (buf.val ++ rest) = buf.val
  simp [firstK, List.take_append_of_le_length (Nat.le_of_eq hlen.symm), hlen]

omit [DecidableEq N] [Fintype T] [DecidableEq T] in
private theorem toLookahead_self {k : ℕ} (buf : Lookahead k T) :
    toLookahead k buf.val = buf := by
  apply Subtype.ext; change firstK k buf.val = buf.val
  simp [firstK, List.take_of_length_le buf.property]

private theorem stack_len_ge_rhs_of_complete {G : LRGrammar N T} {k : ℕ} {cfg : SRConfig G k}
    (hinv : StackValid G k cfg.stack) {idx : Fin G.prods.length} {buf : Lookahead k T}
    (hmem : lrkCompleteItem G k idx buf ∈ cfg.topState) :
    (G.prods[idx]).rhs.length ≤ cfg.stack.length := by
  have htop : cfg.topState = (lrkAutomaton G k).eval cfg.syms := by
    cases hst : cfg.stack with
    | nil => simp [SRConfig.topState, SRConfig.syms, hst, DFA.eval, lrkAutomaton]
    | cons hd tl =>
        rcases hd with ⟨_, q⟩; rw [hst] at hinv; simp [SRConfig.topState, SRConfig.syms, hst, hinv.2]
  rw [htop, mem_lrkAutomaton_eval_iff_itemKValid] at hmem
  rcases hmem with ⟨α, _, _, hsyms, _⟩
  have hseen : (lrkCompleteItem G k idx buf).core.seen = (liftProd (G.prods[idx])).rhs := by
    simp [lrkCompleteItem, LR0Item.seen, LR0Item.rule, augment, liftProd, liftSyms]
  rw [hseen] at hsyms
  have hlen := congrArg List.length hsyms
  simp only [SRConfig.syms, List.length_reverse, List.length_map, List.length_append,
    liftProd, liftSyms] at hlen
  omega

private theorem no_accept_when_complete {G : LRGrammar N T} {k : ℕ} (hLR : IsLRk G k)
    {cfg : SRConfig G k} (hinv : StackValid G k cfg.stack)
    {idx : Fin G.prods.length} {buf : Lookahead k T}
    (hmem : lrkCompleteItem G k idx buf ∈ cfg.topState) :
    ¬ (lrkAcceptItem G k ∈ cfg.topState ∧ buf.val = []) := by
  rintro ⟨hacc, hbuf0⟩
  have htop : cfg.topState = (lrkAutomaton G k).eval cfg.syms := by
    cases hst : cfg.stack with
    | nil => simp [SRConfig.topState, SRConfig.syms, hst, DFA.eval, lrkAutomaton]
    | cons hd tl =>
        rcases hd with ⟨_, q⟩; rw [hst] at hinv; simp [SRConfig.topState, SRConfig.syms, hst, hinv.2]
  have hCF := (isLRk_iff_lrkConflictFree G k).mp hLR
  unfold LRkConflictFree decideIsLRk at hCF; rw [decide_eq_true_eq] at hCF
  have hreach : cfg.topState ∈ lrkReachableStates G k := by
    rw [htop]
    exact (mem_lrkReachableStates_iff G k _).mpr
      ⟨⟨lrkAcceptItem G k, by rwa [← htop]⟩, cfg.syms, rfl⟩
  have hcf := hCF _ hreach
  unfold lrkStateConflictFreeBool at hcf
  simp only [Bool.and_eq_true, beq_iff_eq] at hcf
  have hfilt := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) hcf.1.le
  have hc1 : (lrkAcceptItem G k).core.isComplete = true := by
    simp [lrkAcceptItem, LR0Item.isComplete, LR0Item.rule, augment]
  have hc2 : (lrkCompleteItem G k idx buf).core.isComplete = true := by
    simp [lrkCompleteItem, LR0Item.isComplete, LR0Item.rule, augment, liftProd, liftSyms]
  have hla : (lrkAcceptItem G k).lookahead = (lrkCompleteItem G k idx buf).lookahead :=
    Subtype.ext (by simp [lrkAcceptItem, lrkCompleteItem, emptyLookahead, hbuf0])
  have hmem_f : lrkAcceptItem G k ∈ (cfg.topState.filter fun it₁ => it₁.core.isComplete) :=
    Finset.mem_filter.mpr ⟨hacc, hc1⟩
  rw [← hfilt, Finset.mem_filter] at hmem_f
  have hreq := of_decide_eq_true hmem_f.2 _ hmem hc2 hla
  simp [lrkAcceptItem, lrkCompleteItem, LR0Item.rule, augment, liftProd] at hreq

private theorem sr_reduce_stackValid {G : LRGrammar N T} {k : ℕ} {cfg : SRConfig G k}
    (hinv : StackValid G k cfg.stack) (idx : Fin G.prods.length) :
    let p := G.prods[idx]
    let popped := cfg.stack.drop p.rhs.length
    let qPrev := match popped with | [] => lrkStartState G k | (_, q0) :: _ => q0
    let lhsSym : Sym (Option N) T := .nt (some p.lhs)
    StackValid G k ((lhsSym, gotoK G k qPrev lhsSym) :: popped) := by
  intro p popped qPrev lhsSym
  have hdrop : ∀ (n : ℕ) (stk : List (Sym (Option N) T × LRkState G k)),
      StackValid G k stk → StackValid G k (stk.drop n) := by
    intro n; induction n with
    | zero => intro _ h; exact h
    | succ n' ih => intro stk h; cases stk with | nil => trivial | cons _ tl => exact ih tl h.1
  have hinv_d : StackValid G k popped := hdrop p.rhs.length cfg.stack hinv
  refine ⟨hinv_d, ?_⟩
  cases hpop : popped with
  | nil =>
      dsimp only [qPrev]; rw [hpop]
      change gotoK G k ((lrkAutomaton G k).eval []) lhsSym = (lrkAutomaton G k).eval ([] ++ [lhsSym])
      exact (lrkAutomaton_eval_append_singleton G k [] lhsSym).symm
  | cons hd tl =>
      rcases hd with ⟨Y, q0⟩
      dsimp only [qPrev]; rw [hpop] at hinv_d ⊢
      have hrew : (((Y, q0) :: tl).map Prod.fst).reverse = (tl.map Prod.fst).reverse ++ [Y] := by simp
      rw [hrew, hinv_d.2, ← lrkAutomaton_eval_append_singleton]

private theorem sr_shift_stackValid {G : LRGrammar N T} {k : ℕ} {cfg : SRConfig G k}
    (hinv : StackValid G k cfg.stack) (a : T) :
    StackValid G k ((Sym.tm a, gotoK G k cfg.topState (Sym.tm a)) :: cfg.stack) := by
  refine ⟨hinv, ?_⟩
  cases hst : cfg.stack with
  | nil =>
      simp only [SRConfig.topState, hst, List.map_nil, List.reverse_nil, List.nil_append]
      change gotoK G k ((lrkAutomaton G k).eval []) (Sym.tm a) =
        (lrkAutomaton G k).eval ([] ++ [Sym.tm a])
      exact (lrkAutomaton_eval_append_singleton G k [] (Sym.tm a)).symm
  | cons hd tl =>
      rcases hd with ⟨Y, q0⟩
      rw [hst] at hinv; simp only [SRConfig.topState, hst]
      have hrew : (((Y, q0) :: tl).map Prod.fst).reverse = (tl.map Prod.fst).reverse ++ [Y] := by simp
      rw [hrew, hinv.2, ← lrkAutomaton_eval_append_singleton]

private theorem srStackToDPDA_reduce_eq {G : LRGrammar N T} {k : ℕ} {cfg : SRConfig G k}
    (idx : Fin G.prods.length) (hle : (G.prods[idx]).rhs.length ≤ cfg.stack.length) :
    let p := G.prods[idx]
    let popped := cfg.stack.drop p.rhs.length
    let qPrev := match popped with | [] => lrkStartState G k | (_, q0) :: _ => q0
    (srStackToDPDA cfg.stack)[p.rhs.length]'(by
      simp only [srStackToDPDA, List.length_append, List.length_map, List.length_singleton, p]; omega) = qPrev ∧
    (srStackToDPDA cfg.stack).drop p.rhs.length = srStackToDPDA popped := by
  intro p popped qPrev
  have hdrop : (srStackToDPDA cfg.stack).drop p.rhs.length = srStackToDPDA popped := by
    simp only [srStackToDPDA, popped]
    rw [List.drop_append_of_le_length (by rw [List.length_map]; exact hle), List.map_drop]
  refine ⟨?_, hdrop⟩
  have hlt : p.rhs.length < (srStackToDPDA cfg.stack).length := by
    simp only [srStackToDPDA, List.length_append, List.length_map, List.length_singleton, p]; omega
  have h0 : (srStackToDPDA cfg.stack)[p.rhs.length]'hlt =
      ((srStackToDPDA cfg.stack).drop p.rhs.length)[0]'(by rw [hdrop]; simp [srStackToDPDA]) := by
    simp [List.getElem_drop]
  rw [h0]
  have h1 : ((srStackToDPDA cfg.stack).drop p.rhs.length)[0]'(by rw [hdrop]; simp [srStackToDPDA]) =
      (srStackToDPDA popped)[0]'(by simp [srStackToDPDA]) := by
    congr 1
  rw [h1]
  cases hpop : popped with
  | nil => simp [qPrev, hpop, srStackToDPDA]
  | cons hd tl => rcases hd with ⟨_, q0⟩; simp [qPrev, hpop, srStackToDPDA]

/-- Helper: unified Phase-1/Phase-2 inversion of a `reduce idx` transition in `lrkToDPDA`. -/
private theorem lrkToDPDA_reduce_inv (G : LRGrammar N T) (k : ℕ) (isP2 : Bool)
    (cfg : SRConfig G k) (buf : Lookahead k T) (streak : LRkStreak G k) (rest : List T)
    (idx : Fin G.prods.length) (n : ℕ)
    (hinv : StackValid G k cfg.stack)
    (hcomp : lrkCompleteItem G k idx buf ∈ cfg.topState)
    (hp2 : isP2 = true → rest = [])
    (hstep_out : ∀ tl, srStackToDPDA cfg.stack = cfg.topState :: tl →
      (lrkToDPDA G k).stepCfg ⟨mkReady G k isP2 buf streak, cfg.topState :: tl, rest⟩ =
        let m := (G.prods[idx]).rhs.length
        if m = 0 then
          if hs : streak.val < Fintype.card (LRkState G k) then
            some ⟨mkReady G k isP2 buf ⟨streak.val + 1, by omega⟩,
              gotoK G k cfg.topState (.nt (some (G.prods[idx]).lhs)) :: cfg.topState :: tl, rest⟩
          else none
        else if m = 1 then some ⟨mkPush G k isP2 buf idx, tl, rest⟩
        else
          some ⟨mkPop G k isP2 buf idx ⟨m - 2, by have := rhs_le_maxRhsLen_local G idx; omega⟩,
            tl, rest⟩)
    (hrun : (lrkToDPDA G k).runSteps (n + 1)
      ⟨mkReady G k isP2 buf streak, srStackToDPDA cfg.stack, rest⟩ =
      some (lrkToDPDA G k).acceptCfg) :
    let p := G.prods[idx]
    let popped := cfg.stack.drop p.rhs.length
    let qPrev := match popped with | [] => lrkStartState G k | (_, q0) :: _ => q0
    let lhsSym : Sym (Option N) T := .nt (some p.lhs)
    let cfg' : SRConfig G k := ⟨(lhsSym, gotoK G k qPrev lhsSym) :: popped, cfg.input, idx :: cfg.trace⟩
    ∃ (n' : ℕ) (st' : LRkStreak G k), n' < n + 1 ∧
      (lrkToDPDA G k).runSteps n' ⟨mkReady G k isP2 buf st', srStackToDPDA cfg'.stack, rest⟩ =
        some (lrkToDPDA G k).acceptCfg := by
  intro p popped qPrev lhsSym cfg'
  rcases srStackToDPDA_head cfg with ⟨stk_tl, hstk_hd⟩
  have hle_stk := stack_len_ge_rhs_of_complete hinv hcomp
  have ⟨hqprev, hdrop_eq⟩ := srStackToDPDA_reduce_eq idx hle_stk
  rw [hstk_hd, KnuthDPDA.runSteps] at hrun
  erw [hstep_out stk_tl hstk_hd] at hrun
  dsimp only at hrun
  by_cases hm0 : p.rhs.length = 0
  · have hpop0 : popped = cfg.stack := by simp [popped, hm0]
    simp only [p] at hm0
    simp only [hm0, ↓reduceIte] at hrun
    by_cases hs : streak.val < Fintype.card (LRkState G k)
    · simp only [hs, ↓reduceDIte] at hrun
      have hqp0 : qPrev = cfg.topState := by
        dsimp only [qPrev]; rw [hpop0]
        cases h : cfg.stack <;> simp [SRConfig.topState, h]
      have hstk' : gotoK G k cfg.topState lhsSym :: cfg.topState :: stk_tl =
          srStackToDPDA cfg'.stack := by
        rw [← hstk_hd]; simp [cfg', srStackToDPDA, hpop0, hqp0, lhsSym]
      erw [hstk'] at hrun
      exact ⟨n, ⟨streak.val + 1, by omega⟩, by omega, hrun⟩
    · simp only [hs, ↓reduceDIte] at hrun; cases hrun
  · have hle_p : p.rhs.length ≤ cfg.stack.length := hle_stk
    simp only [p] at hm0
    simp only [hm0, ↓reduceIte] at hrun
    by_cases hm1 : p.rhs.length = 1
    · have hm1' : (G.prods[idx]).rhs.length = 1 := hm1
      simp only [hm1', ↓reduceIte] at hrun
      cases n with
      | zero =>
          cases isP2 <;>
            simp [mkPush, p1Push, p2Push, p2Drain, lrkToDPDA, KnuthDPDA.runSteps,
              KnuthDPDA.acceptCfg] at hrun
      | succ n2 =>
          have htl_ne : stk_tl ≠ [] := by
            intro h0; have := congrArg List.length hstk_hd; rw [h0] at this
            simp only [srStackToDPDA, List.length_append, List.length_map,
              List.length_cons, List.length_nil] at this; omega
          cases htl : stk_tl with
          | nil => exact False.elim (htl_ne htl)
          | cons q1 tl1 =>
              rw [htl] at hrun
              have hstep_push : (lrkToDPDA G k).stepCfg ⟨mkPush G k isP2 buf idx, q1 :: tl1, rest⟩ =
                  some ⟨mkReady G k isP2 buf (zeroStreak G k),
                    gotoK G k q1 lhsSym :: q1 :: tl1, rest⟩ := by
                cases isP2 with
                | false => simp [mkPush, mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1, lhsSym, p]
                | true =>
                    have h0 := hp2 rfl; subst h0
                    simp [mkPush, mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep2, lhsSym, p]
              rw [KnuthDPDA.runSteps] at hrun
              erw [hstep_push] at hrun
              have hq1_eq : q1 = qPrev := by
                dsimp only [qPrev, popped, p]; rw [← hqprev]
                have h1 : (srStackToDPDA cfg.stack)[(G.prods[idx]).rhs.length]'(by
                    simp only [srStackToDPDA, List.length_append, List.length_map,
                      List.length_singleton]; omega) =
                    (cfg.topState :: q1 :: tl1)[1]'(by simp) := by
                  simp only [hstk_hd, htl, hm1']
                exact h1.symm
              have htl1_eq : q1 :: tl1 = srStackToDPDA popped := by
                dsimp only [popped, p]; rw [← hdrop_eq]
                have h1 : (srStackToDPDA cfg.stack).drop (G.prods[idx]).rhs.length =
                    (cfg.topState :: q1 :: tl1).drop 1 := by
                  simp only [hstk_hd, htl, hm1']
                exact h1.symm
              have hstk' : gotoK G k q1 lhsSym :: q1 :: tl1 = srStackToDPDA cfg'.stack := by
                change _ = gotoK G k qPrev lhsSym :: srStackToDPDA popped
                rw [htl1_eq, hq1_eq]
              erw [hstk'] at hrun
              exact ⟨n2, zeroStreak G k, by omega, hrun⟩
    · have hm1' : (G.prods[idx]).rhs.length ≠ 1 := hm1
      simp only [hm1', ↓reduceIte] at hrun
      have hr_len : (G.prods[idx]).rhs.length - 2 + 1 < stk_tl.length := by
        have := congrArg List.length hstk_hd
        simp only [srStackToDPDA, List.length_append, List.length_map,
          List.length_cons] at this; omega
      rcases lrkToDPDA_pop_inv G k isP2 buf idx rest hp2 ((G.prods[idx]).rhs.length - 2)
        (by have := rhs_le_maxRhsLen_local G idx; omega) n stk_tl hr_len hrun with
        ⟨n2, hlt2, hrun2⟩
      have hq_idx : stk_tl[(G.prods[idx]).rhs.length - 2 + 1]'hr_len = qPrev := by
        dsimp only [qPrev, popped, p]; rw [← hqprev]
        have hget : ∀ (m : ℕ) (hm : m = ((G.prods[idx]).rhs.length - 2 + 1) + 1)
            (hl : m < (cfg.topState :: stk_tl).length),
            (cfg.topState :: stk_tl)[m]'hl = stk_tl[(G.prods[idx]).rhs.length - 2 + 1]'hr_len := by
          intro m hm hl; subst hm; rfl
        have h1 := hget (G.prods[idx]).rhs.length (by omega)
          (by rw [← hstk_hd]; simp only [srStackToDPDA, List.length_append, List.length_map,
                List.length_singleton]; omega)
        rw [← h1]; congr 1; exact hstk_hd.symm
      have htl_drop : stk_tl.drop ((G.prods[idx]).rhs.length - 2 + 1) = srStackToDPDA popped := by
        dsimp only [popped, p]; rw [← hdrop_eq]
        have hsub : (G.prods[idx]).rhs.length = ((G.prods[idx]).rhs.length - 2 + 1) + 1 := by omega
        rw [hsub, hstk_hd]; simp
      have hstk' : gotoK G k (stk_tl[(G.prods[idx]).rhs.length - 2 + 1]'hr_len)
            (.nt (some (G.prods[idx]).lhs)) ::
          stk_tl.drop ((G.prods[idx]).rhs.length - 2 + 1) = srStackToDPDA cfg'.stack := by
        change _ = gotoK G k qPrev (.nt (some (G.prods[idx]).lhs)) :: srStackToDPDA popped
        rw [hq_idx, htl_drop]
      erw [hstk'] at hrun2
      exact ⟨n2, zeroStreak G k, by omega, hrun2⟩

/-- Soundness of `lrkToDPDA`: any accepting DPDA run from a valid `SRConfig` implies `runLRkParserFuel`
accepts from that `SRConfig`. -/
private theorem lrkToDPDA_sound_aux (G : LRGrammar N T) (k : ℕ) (hLR : IsLRk G k) :
    ∀ (n : ℕ) (isP2 : Bool) (cfg : SRConfig G k)
      (buf : Lookahead k T) (streak : LRkStreak G k) (rest : List T),
      StackValid G k cfg.stack →
      (isP2 = true → rest = []) →
      cfg.input = buf.val ++ rest →
      (lrkToDPDA G k).runSteps n ⟨mkReady G k isP2 buf streak, srStackToDPDA cfg.stack, rest⟩ =
        some (lrkToDPDA G k).acceptCfg →
      ∃ fuel tr, runLRkParserFuel G k fuel cfg = some tr := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro isP2 cfg buf streak rest hinv hp2 hinp hrun
      rcases srStackToDPDA_head cfg with ⟨stk_tl, hstk_hd⟩
      have hred_step : ∀ (idx : Fin G.prods.length),
          lrkAction G k cfg.topState cfg.input = .reduce idx →
          let p := G.prods[idx]
          let popped := cfg.stack.drop p.rhs.length
          let qPrev := match popped with | [] => lrkStartState G k | (_, q0) :: _ => q0
          let lhsSym : Sym (Option N) T := .nt (some p.lhs)
          let cfg' : SRConfig G k := ⟨(lhsSym, gotoK G k qPrev lhsSym) :: popped, cfg.input, idx :: cfg.trace⟩
          (∃ fuel tr, runLRkParserFuel G k fuel cfg' = some tr) →
          ∃ fuel tr, runLRkParserFuel G k fuel cfg = some tr := by
        intro idx hact p popped qPrev lhsSym cfg' ⟨fuel, tr, hf⟩
        exact ⟨fuel + 1, tr, by rw [runLRkParserFuel]; dsimp only [srStep]; rw [hact]; exact hf⟩
      have hsh_step : ∀ (a : T) (inp' : List T),
          cfg.input = a :: inp' →
          lrkAction G k cfg.topState cfg.input = .shift →
          let cfg' : SRConfig G k := ⟨(.tm a, gotoK G k cfg.topState (.tm a)) :: cfg.stack, inp', cfg.trace⟩
          (∃ fuel tr, runLRkParserFuel G k fuel cfg' = some tr) →
          ∃ fuel tr, runLRkParserFuel G k fuel cfg = some tr := by
        intro a inp' hi hact cfg' ⟨fuel, tr, hf⟩
        exact ⟨fuel + 1, tr, by rw [runLRkParserFuel]; dsimp only [srStep]; rw [hact, hi]; exact hf⟩
      cases n with
      | zero =>
          cases isP2 <;>
            simp [mkReady, p1Ready, p2Ready, p2Drain, lrkToDPDA, KnuthDPDA.runSteps,
              KnuthDPDA.acceptCfg] at hrun
      | succ n1 =>
          cases isP2 with
          | false =>
              by_cases hlt : buf.val.length < k
              · rw [hstk_hd, KnuthDPDA.runSteps] at hrun
                simp only [mkReady, Bool.false_eq_true, ↓reduceIte, KnuthDPDA.stepCfg, lrkToDPDA,
                  lrkStep1, hlt, ↓reduceDIte] at hrun
                cases rest with
                | nil =>
                    rw [← hstk_hd] at hrun
                    exact ih n1 (by omega) true cfg buf (zeroStreak G k) [] hinv (fun _ => rfl) hinp hrun
                | cons a rest' =>
                    rw [← hstk_hd] at hrun
                    exact ih n1 (by omega) false cfg (snocBuf buf a hlt) (zeroStreak G k) rest' hinv
                      (by simp) (by simpa [snocBuf, List.append_assoc] using hinp) hrun
              · have hlen_k : buf.val.length = k := Nat.le_antisymm buf.property (Nat.le_of_not_lt hlt)
                have hlook : toLookahead k cfg.input = buf := by
                  rw [hinp]; exact toLookahead_append_of_len_eq buf rest hlen_k
                cases hfind : findComplete G k cfg.topState buf with
                | some idx =>
                    have hcomp : lrkCompleteItem G k idx buf ∈ cfg.topState := by
                      unfold findComplete at hfind
                      have hp := List.find?_some hfind; exact of_decide_eq_true hp
                    have hnot_acc : ¬ (lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = []) := by
                      rintro ⟨ha, hi0⟩
                      have hb0 : buf.val = [] := by rw [hi0] at hinp; exact (List.append_eq_nil_iff.mp hinp.symm).1
                      exact no_accept_when_complete hLR hinv hcomp ⟨ha, hb0⟩
                    have hact : lrkAction G k cfg.topState cfg.input = .reduce idx := by
                      unfold lrkAction; simp only [hnot_acc, ↓reduceIte, hlook]
                      unfold findComplete at hfind; rw [hfind]
                    apply hred_step idx hact
                    rcases lrkToDPDA_reduce_inv G k false cfg buf streak rest idx n1 hinv hcomp (by simp)
                      (fun tl _ => by
                        simp only [mkReady, mkPush, mkPop, Bool.false_eq_true, ↓reduceIte,
                          KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1, hlt, ↓reduceDIte, hfind]
                        split_ifs <;> rfl)
                      hrun with ⟨n', st', hlt', hrun'⟩
                    exact ih n' hlt' false _ buf st' rest (sr_reduce_stackValid hinv idx) (by simp) hinp hrun'
                | none =>
                    rw [hstk_hd, KnuthDPDA.runSteps] at hrun
                    simp only [mkReady, Bool.false_eq_true, ↓reduceIte, KnuthDPDA.stepCfg, lrkToDPDA,
                      lrkStep1, hlt, ↓reduceDIte, hfind] at hrun
                    rcases buf with ⟨bval, hbl⟩
                    cases bval with
                    | nil =>
                        dsimp only at hrun hinp hlook hfind
                        rw [List.nil_append] at hinp
                        cases rest with
                        | nil =>
                            rw [← hstk_hd] at hrun
                            exact ih n1 (by omega) true cfg (emptyLookahead k) (zeroStreak G k) [] hinv
                              (fun _ => rfl) (by simpa [emptyLookahead] using hinp) hrun
                        | cons a rest' =>
                            dsimp only at hrun
                            by_cases hne : (gotoK G k cfg.topState (.tm a)).Nonempty
                            · simp only [hne, ↓reduceIte] at hrun
                              have hna : ¬ (lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = []) := by rw [hinp]; simp
                              have hact : lrkAction G k cfg.topState cfg.input = .shift := by
                                unfold lrkAction; simp only [hna, ↓reduceIte, hlook]
                                unfold findComplete at hfind; rw [hfind, hinp]; simp [hne]
                              apply hsh_step a rest' hinp hact
                              let cfg' : SRConfig G k :=
                                ⟨(.tm a, gotoK G k cfg.topState (.tm a)) :: cfg.stack, rest', cfg.trace⟩
                              have hstk' : gotoK G k cfg.topState (.tm a) :: cfg.topState :: stk_tl =
                                  srStackToDPDA cfg'.stack := by
                                rw [← hstk_hd]; simp [cfg', srStackToDPDA]
                              rw [hstk'] at hrun
                              exact ih n1 (by omega) false cfg' (emptyLookahead k) (zeroStreak G k) rest'
                                (sr_shift_stackValid hinv a) (by simp) rfl hrun
                            · simp only [hne, ↓reduceIte] at hrun; cases hrun
                    | cons a brest =>
                        dsimp only at hrun hinp hlook hfind
                        by_cases hne : (gotoK G k cfg.topState (.tm a)).Nonempty
                        · simp only [hne, ↓reduceIte] at hrun
                          have hi_c : cfg.input = a :: (brest ++ rest) := by simpa using hinp
                          have hna : ¬ (lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = []) := by rw [hi_c]; simp
                          have hact : lrkAction G k cfg.topState cfg.input = .shift := by
                            unfold lrkAction; simp only [hna, ↓reduceIte, hlook]
                            unfold findComplete at hfind; rw [hfind, hi_c]; simp [hne]
                          apply hsh_step a (brest ++ rest) hi_c hact
                          let cfg' : SRConfig G k :=
                            ⟨(.tm a, gotoK G k cfg.topState (.tm a)) :: cfg.stack, brest ++ rest, cfg.trace⟩
                          have hstk' : gotoK G k cfg.topState (.tm a) :: cfg.topState :: stk_tl =
                              srStackToDPDA cfg'.stack := by
                            rw [← hstk_hd]; simp [cfg', srStackToDPDA]
                          rw [hstk'] at hrun
                          exact ih n1 (by omega) false cfg' ⟨brest, by simp at hbl; omega⟩ (zeroStreak G k) rest
                            (sr_shift_stackValid hinv a) (by simp) rfl hrun
                        · simp only [hne, ↓reduceIte] at hrun; cases hrun
          | true =>
              have hr0 := hp2 rfl; subst hr0; rw [List.append_nil] at hinp
              have hlook : toLookahead k cfg.input = buf := by rw [hinp]; exact toLookahead_self buf
              by_cases hacc : lrkAcceptItem G k ∈ cfg.topState ∧ buf.val = []
              · have hact : lrkAction G k cfg.topState cfg.input = .accept := by
                  unfold lrkAction; simp [hacc.1, hinp, hacc.2]
                exact ⟨1, cfg.trace, by simp [runLRkParserFuel, srStep, hact]⟩
              · cases hfind : findComplete G k cfg.topState buf with
                | some idx =>
                    have hcomp : lrkCompleteItem G k idx buf ∈ cfg.topState := by
                      unfold findComplete at hfind
                      have hp := List.find?_some hfind; exact of_decide_eq_true hp
                    have hna : ¬ (lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = []) := by rw [hinp]; exact hacc
                    have hact : lrkAction G k cfg.topState cfg.input = .reduce idx := by
                      unfold lrkAction; simp only [hna, ↓reduceIte, hlook]
                      unfold findComplete at hfind; rw [hfind]
                    apply hred_step idx hact
                    rcases lrkToDPDA_reduce_inv G k true cfg buf streak [] idx n1 hinv hcomp (fun _ => rfl)
                      (fun tl _ => by
                        simp only [mkReady, mkPush, mkPop, ↓reduceIte, KnuthDPDA.stepCfg,
                          lrkToDPDA, lrkStep2, hacc, hfind]
                        split_ifs <;> rfl)
                      hrun with ⟨n', st', hlt', hrun'⟩
                    exact ih n' hlt' true _ buf st' [] (sr_reduce_stackValid hinv idx) (fun _ => rfl)
                      (by simpa using hinp) hrun'
                | none =>
                    rw [hstk_hd, KnuthDPDA.runSteps] at hrun
                    simp only [mkReady, ↓reduceIte, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep2, hacc,
                      hfind] at hrun
                    rcases buf with ⟨bval, hbl⟩
                    cases bval with
                    | nil => cases hrun
                    | cons a brest =>
                        dsimp only at hrun hinp hlook hfind
                        by_cases hne : (gotoK G k cfg.topState (.tm a)).Nonempty
                        · simp only [hne, ↓reduceIte] at hrun
                          have hna : ¬ (lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = []) := by rw [hinp]; simp
                          have hact : lrkAction G k cfg.topState cfg.input = .shift := by
                            unfold lrkAction; simp only [hna, ↓reduceIte, hlook]
                            unfold findComplete at hfind; rw [hfind, hinp]; simp [hne]
                          apply hsh_step a brest hinp hact
                          let cfg' : SRConfig G k :=
                            ⟨(.tm a, gotoK G k cfg.topState (.tm a)) :: cfg.stack, brest, cfg.trace⟩
                          have hstk' : gotoK G k cfg.topState (.tm a) :: cfg.topState :: stk_tl =
                              srStackToDPDA cfg'.stack := by
                            rw [← hstk_hd]; simp [cfg', srStackToDPDA]
                          rw [hstk'] at hrun
                          exact ih n1 (by omega) true cfg' ⟨brest, by simp at hbl; omega⟩ (zeroStreak G k) []
                            (sr_shift_stackValid hinv a) (fun _ => rfl) (by simp [cfg']) hrun
                        · simp only [hne, ↓reduceIte] at hrun; cases hrun

/-- Pure `ε`-reduction transition on an `LR(k)` top state for fixed input `inp`. -/
private def zeroRedNext (G : LRGrammar N T) (k : ℕ) (inp : List T) (q : LRkState G k) :
    Option (LRkState G k) :=
  match lrkAction G k q inp with
  | .reduce idx =>
      if (G.prods[idx]).rhs.length = 0 then
        some (gotoK G k q (.nt (some (G.prods[idx]).lhs)))
      else none
  | _ => none

private theorem zeroRedNext_iterate_srStep (G : LRGrammar N T) (k : ℕ) :
    ∀ (m : ℕ) (cfg : SRConfig G k) (q : LRkState G k),
      (∀ t < m, ∃ q', zeroRedNext G k cfg.input
        ((fun s => (zeroRedNext G k cfg.input s).getD s)^[t] cfg.topState) = some q') →
      q = (fun s => (zeroRedNext G k cfg.input s).getD s)^[m] cfg.topState →
      ∃ cfg', cfg'.topState = q ∧ cfg'.input = cfg.input ∧
        ∀ fuel, runLRkParserFuel G k (m + fuel) cfg = runLRkParserFuel G k fuel cfg' := by
  intro m; induction m with
  | zero => intro cfg q _ hq; exact ⟨cfg, hq.symm, rfl, fun _ => by simp⟩
  | succ m' ih =>
      intro cfg q hall hq
      have h0 := hall 0 (Nat.succ_pos m')
      simp only [Function.iterate_zero, id_eq] at h0
      rcases h0 with ⟨q1, hq1⟩
      unfold zeroRedNext at hq1
      cases hact : lrkAction G k cfg.topState cfg.input with
      | accept | error | shift => rw [hact] at hq1; cases hq1
      | reduce idx =>
          rw [hact] at hq1
          by_cases hm0 : (G.prods[idx]).rhs.length = 0
          · simp only [hm0, ↓reduceIte, Option.some.injEq] at hq1
            let cfg1 : SRConfig G k :=
              ⟨(.nt (some (G.prods[idx]).lhs), q1) :: cfg.stack, cfg.input, idx :: cfg.trace⟩
            have hst1 : srStep G k cfg = .cont cfg1 := by
              dsimp only [srStep]; rw [hact]; dsimp only
              rw [hm0, List.drop_zero]
              have hqp : (match cfg.stack with | [] => lrkStartState G k | (_, q0) :: _ => q0) =
                  cfg.topState := rfl
              change SRStepOut.cont ⟨(.nt (some (G.prods[idx]).lhs),
                  gotoK G k (match cfg.stack with | [] => lrkStartState G k | (_, q0) :: _ => q0)
                    (.nt (some (G.prods[idx]).lhs))) :: cfg.stack, cfg.input, idx :: cfg.trace⟩ =
                SRStepOut.cont cfg1
              rw [hqp, hq1]
            have htop1 : cfg1.topState =
                (fun s => (zeroRedNext G k cfg.input s).getD s) cfg.topState := by
              have hzn : zeroRedNext G k cfg.input cfg.topState = some q1 := by
                rw [zeroRedNext, hact]; simp only [hm0, ↓reduceIte, hq1]
              change q1 = (zeroRedNext G k cfg.input cfg.topState).getD cfg.topState
              rw [hzn]; rfl
            have hall' : ∀ t < m', ∃ q', zeroRedNext G k cfg1.input
                ((fun s => (zeroRedNext G k cfg1.input s).getD s)^[t] cfg1.topState) = some q' := by
              intro t ht
              have hstep_t := hall (t + 1) (by omega)
              rw [Function.iterate_succ_apply] at hstep_t
              change ∃ q', zeroRedNext G k cfg.input
                ((fun s => (zeroRedNext G k cfg.input s).getD s)^[t] cfg1.topState) = some q'
              rwa [htop1]
            have hq' : q = (fun s => (zeroRedNext G k cfg1.input s).getD s)^[m'] cfg1.topState := by
              rw [Function.iterate_succ_apply] at hq
              change q = (fun s => (zeroRedNext G k cfg.input s).getD s)^[m'] cfg1.topState
              rwa [htop1]
            rcases ih cfg1 q hall' hq' with ⟨cfg', htop', hinp', hrun'⟩
            refine ⟨cfg', htop', hinp', fun fuel => ?_⟩
            rw [show m' + 1 + fuel = (m' + fuel) + 1 by omega, runLRkParserFuel, hst1]
            exact hrun' fuel
          · simp only [hm0, ↓reduceIte] at hq1; cases hq1

private theorem accepting_zeroRed_chain_lt (G : LRGrammar N T) (k : ℕ)
    {fuel : ℕ} {cfg : SRConfig G k} {tr : List (Fin G.prods.length)}
    (hacc : runLRkParserFuel G k fuel cfg = some tr) :
    ∃ d ≤ Fintype.card (LRkState G k),
      zeroRedNext G k cfg.input
        ((fun s => (zeroRedNext G k cfg.input s).getD s)^[d] cfg.topState) = none := by
  let f := fun s => (zeroRedNext G k cfg.input s).getD s
  by_contra hno; push Not at hno
  have hall : ∀ t ≤ Fintype.card (LRkState G k),
      ∃ q', zeroRedNext G k cfg.input (f^[t] cfg.topState) = some q' := by
    intro t ht
    cases h : zeroRedNext G k cfg.input (f^[t] cfg.topState) with
    | none => exact False.elim (hno t ht h)
    | some q' => exact ⟨q', rfl⟩
  let g : Fin (Fintype.card (LRkState G k) + 1) → LRkState G k := fun i => f^[i.val] cfg.topState
  rcases Fintype.exists_ne_map_eq_of_card_lt g (by simp) with ⟨i, j, hne, hge⟩
  have hex : ∃ a b : ℕ, a < b ∧ b ≤ Fintype.card (LRkState G k) ∧ f^[a] cfg.topState = f^[b] cfg.topState := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact ⟨i.val, j.val, hlt, Nat.le_of_lt_succ j.isLt, hge⟩
    · exact ⟨j.val, i.val, hgt, Nat.le_of_lt_succ i.isLt, hge.symm⟩
  rcases hex with ⟨a, b, hab, hb, hfix⟩
  have hper : ∀ t : ℕ, ∃ q', zeroRedNext G k cfg.input (f^[t] cfg.topState) = some q' := by
    intro t
    by_cases htb : t < b
    · exact hall t (by omega)
    · have hstep_per : ∀ q_k r : ℕ, f^[a + q_k * (b - a) + r] cfg.topState = f^[a + r] cfg.topState := by
        intro q_k; induction q_k with
        | zero => intro r; simp
        | succ q' ihq =>
            intro r
            have hrew : a + (q' + 1) * (b - a) + r = (q' * (b - a) + r) + b := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [hrew, Function.iterate_add_apply, ← hfix, ← Function.iterate_add_apply]
            have hrew2 : q' * (b - a) + r + a = a + q' * (b - a) + r := by omega
            rw [hrew2]; exact ihq r
      have hdiv : a + ((t - a) / (b - a)) * (b - a) + (t - a) % (b - a) = t := by
        have := Nat.div_add_mod (t - a) (b - a); rw [Nat.mul_comm] at this; omega
      have hfeq : f^[t] cfg.topState = f^[a + (t - a) % (b - a)] cfg.topState := by
        conv_lhs => rw [← hdiv]
        exact hstep_per _ _
      rw [hfeq]; exact hall (a + (t - a) % (b - a)) (by have := Nat.mod_lt (t - a) (by omega : 0 < b - a); omega)
  rcases zeroRedNext_iterate_srStep G k fuel cfg (f^[fuel] cfg.topState)
    (fun t _ => by dsimp only [f] at hper; exact hper t) (by dsimp only [f]) with ⟨cfg', _, _, hrun'⟩
  have h0 := hrun' 0; rw [Nat.add_zero] at h0; rw [h0] at hacc; simp [runLRkParserFuel] at hacc

/-- Helper: unified Phase-1/Phase-2 forward simulation of a `reduce idx` step in `lrkToDPDA`. -/
private theorem lrkToDPDA_reduce_fwd (G : LRGrammar N T) (k : ℕ) (isP2 : Bool)
    (cfg : SRConfig G k) (buf : Lookahead k T) (streak : LRkStreak G k) (rest : List T)
    (idx : Fin G.prods.length)
    (hinv : StackValid G k cfg.stack)
    (hcomp : lrkCompleteItem G k idx buf ∈ cfg.topState)
    (hp2 : isP2 = true → rest = [])
    (hstep_out : ∀ tl, srStackToDPDA cfg.stack = cfg.topState :: tl →
      (lrkToDPDA G k).stepCfg ⟨mkReady G k isP2 buf streak, cfg.topState :: tl, rest⟩ =
        let m := (G.prods[idx]).rhs.length
        if m = 0 then
          if hs : streak.val < Fintype.card (LRkState G k) then
            some ⟨mkReady G k isP2 buf ⟨streak.val + 1, by omega⟩,
              gotoK G k cfg.topState (.nt (some (G.prods[idx]).lhs)) :: cfg.topState :: tl, rest⟩
          else none
        else if m = 1 then some ⟨mkPush G k isP2 buf idx, tl, rest⟩
        else
          some ⟨mkPop G k isP2 buf idx ⟨m - 2, by have := rhs_le_maxRhsLen_local G idx; omega⟩,
            tl, rest⟩)
    (hm0_ok : (G.prods[idx]).rhs.length = 0 → streak.val < Fintype.card (LRkState G k)) :
    let p := G.prods[idx]
    let popped := cfg.stack.drop p.rhs.length
    let qPrev := match popped with | [] => lrkStartState G k | (_, q0) :: _ => q0
    let lhsSym : Sym (Option N) T := .nt (some p.lhs)
    let cfg' : SRConfig G k := ⟨(lhsSym, gotoK G k qPrev lhsSym) :: popped, cfg.input, idx :: cfg.trace⟩
    ∃ (steps : ℕ) (st' : LRkStreak G k),
      (if p.rhs.length = 0 then st'.val = streak.val + 1 else st'.val = 0) ∧
      (lrkToDPDA G k).runSteps steps ⟨mkReady G k isP2 buf streak, srStackToDPDA cfg.stack, rest⟩ =
        some ⟨mkReady G k isP2 buf st', srStackToDPDA cfg'.stack, rest⟩ := by
  intro p popped qPrev lhsSym cfg'
  rcases srStackToDPDA_head cfg with ⟨stk_tl, hstk_hd⟩
  have hle_stk := stack_len_ge_rhs_of_complete hinv hcomp
  have ⟨hqprev, hdrop_eq⟩ := srStackToDPDA_reduce_eq idx hle_stk
  by_cases hm0 : p.rhs.length = 0
  · have hs := hm0_ok hm0
    have hpop0 : popped = cfg.stack := by simp [popped, hm0]
    have hqp0 : qPrev = cfg.topState := by
      dsimp only [qPrev]; rw [hpop0]
      cases h : cfg.stack <;> simp [SRConfig.topState, h]
    have hstk' : gotoK G k cfg.topState lhsSym :: cfg.topState :: stk_tl =
        srStackToDPDA cfg'.stack := by
      rw [← hstk_hd]; simp [cfg', srStackToDPDA, hpop0, hqp0, lhsSym]
    refine ⟨1, ⟨streak.val + 1, by omega⟩, by simp [hm0], ?_⟩
    rw [hstk_hd, KnuthDPDA.runSteps]
    erw [hstep_out stk_tl hstk_hd]
    dsimp only
    simp only [p] at hm0; simp only [hm0, ↓reduceIte, hs, ↓reduceDIte, KnuthDPDA.runSteps]
    exact congrArg some (by
      change DPDAConfig.mk (mkReady G k isP2 buf ⟨streak.val + 1, _⟩)
          (gotoK G k cfg.topState lhsSym :: cfg.topState :: stk_tl) rest =
        DPDAConfig.mk (mkReady G k isP2 buf ⟨streak.val + 1, _⟩) (srStackToDPDA cfg'.stack) rest
      erw [hstk'])
  · refine ⟨(p.rhs.length - 1) + 2, zeroStreak G k, by simp [hm0, zeroStreak], ?_⟩
    have hle_p : p.rhs.length ≤ cfg.stack.length := hle_stk
    by_cases hm1 : p.rhs.length = 1
    · have htl_ne : stk_tl ≠ [] := by
        intro h0; have := congrArg List.length hstk_hd; rw [h0] at this
        simp only [srStackToDPDA, List.length_append, List.length_map,
          List.length_cons, List.length_nil] at this; omega
      cases htl : stk_tl with
      | nil => exact False.elim (htl_ne htl)
      | cons q1 tl1 =>
          have hq1_eq : q1 = qPrev := by
            dsimp only [qPrev, popped, p]; rw [← hqprev]; simp [p] at hm1; simp [hm1, hstk_hd, htl]
          have htl1_eq : q1 :: tl1 = srStackToDPDA popped := by
            dsimp only [popped, p]; rw [← hdrop_eq]; simp [p] at hm1; simp [hm1, hstk_hd, htl]
          have hstk' : gotoK G k q1 lhsSym :: q1 :: tl1 = srStackToDPDA cfg'.stack := by
            change _ = gotoK G k qPrev lhsSym :: srStackToDPDA popped
            rw [htl1_eq, hq1_eq]
          have hstep1 : (lrkToDPDA G k).stepCfg
              ⟨mkReady G k isP2 buf streak, srStackToDPDA cfg.stack, rest⟩ =
              some ⟨mkPush G k isP2 buf idx, q1 :: tl1, rest⟩ := by
            rw [hstk_hd, htl]
            erw [hstep_out (q1 :: tl1) (by rw [hstk_hd, htl])]
            dsimp only
            simp only [p] at hm1
            simp only [hm1]
            split_ifs <;> first | contradiction | omega | rfl
          have hstep2 : (lrkToDPDA G k).stepCfg ⟨mkPush G k isP2 buf idx, q1 :: tl1, rest⟩ =
              some ⟨mkReady G k isP2 buf (zeroStreak G k), srStackToDPDA cfg'.stack, rest⟩ := by
            rw [← hstk']
            cases isP2 with
            | false => simp [mkPush, mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1, lhsSym, p]
            | true =>
                have h0 := hp2 rfl; subst h0
                simp [mkPush, mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep2, lhsSym, p]
          rw [show (p.rhs.length - 1) + 2 = 2 by omega]
          simp only [KnuthDPDA.runSteps, hstep1, hstep2]
    · have hr_len : p.rhs.length - 2 + 1 < stk_tl.length := by
        have := congrArg List.length hstk_hd
        simp only [srStackToDPDA, List.length_append, List.length_map,
          List.length_cons] at this; omega
      have hq_idx : stk_tl[p.rhs.length - 2 + 1]'hr_len = qPrev := by
        dsimp only [qPrev, popped, p]; rw [← hqprev]
        have hsub : (G.prods[idx]).rhs.length = (p.rhs.length - 2 + 1) + 1 := by
          change p.rhs.length = _; omega
        have hget : (cfg.topState :: stk_tl)[(G.prods[idx]).rhs.length]'(by
            rw [← hstk_hd]; simp only [srStackToDPDA, List.length_append, List.length_map,
              List.length_singleton]; omega) = stk_tl[p.rhs.length - 2 + 1]'hr_len := by
          simp only [hsub, List.getElem_cons_succ]
        rw [← hget]; congr 1; exact hstk_hd.symm
      have htl_drop : stk_tl.drop (p.rhs.length - 2 + 1) = srStackToDPDA popped := by
        dsimp only [popped, p]; rw [← hdrop_eq]
        have hsub : (G.prods[idx]).rhs.length = (p.rhs.length - 2 + 1) + 1 := by
          change p.rhs.length = _; omega
        rw [hsub, hstk_hd]; simp
      have hstk' : gotoK G k (stk_tl[p.rhs.length - 2 + 1]'hr_len) (.nt (some (G.prods[idx]).lhs)) ::
          stk_tl.drop (p.rhs.length - 2 + 1) = srStackToDPDA cfg'.stack := by
        change _ = gotoK G k qPrev (.nt (some (G.prods[idx]).lhs)) :: srStackToDPDA popped
        rw [hq_idx, htl_drop]
      have hstep1 : (lrkToDPDA G k).stepCfg
          ⟨mkReady G k isP2 buf streak, srStackToDPDA cfg.stack, rest⟩ =
          some ⟨mkPop G k isP2 buf idx ⟨p.rhs.length - 2,
            by have := rhs_le_maxRhsLen_local G idx; simp only [p]; omega⟩, stk_tl, rest⟩ := by
        rw [hstk_hd]
        erw [hstep_out stk_tl hstk_hd]
        dsimp only
        simp only [p] at hm0 hm1; simp only [hm0, hm1, ↓reduceIte]; rfl
      have hpops := lrkToDPDA_pop_steps G k isP2 buf idx rest hp2 (p.rhs.length - 2)
        (by have := rhs_le_maxRhsLen_local G idx; simp only [p]; omega) stk_tl hr_len
      erw [hstk'] at hpops
      rw [show (p.rhs.length - 1) + 2 = (p.rhs.length - 2 + 2) + 1 by omega,
        KnuthDPDA.runSteps, hstep1]
      exact hpops

/-- Completeness of `lrkToDPDA`: any accepting `runLRkParserFuel` run lifts to an accepting
run of `lrkToDPDA G k`. -/
private theorem lrkToDPDA_complete_aux (G : LRGrammar N T) (k : ℕ) (hLR : IsLRk G k) :
    ∀ (fuel : ℕ) (cfg : SRConfig G k) (tr : List (Fin G.prods.length))
      (isP2 : Bool) (buf : Lookahead k T) (streak : LRkStreak G k) (rest : List T) (d : ℕ),
      StackValid G k cfg.stack →
      runLRkParserFuel G k fuel cfg = some tr →
      zeroRedNext G k cfg.input
        ((fun q => (zeroRedNext G k cfg.input q).getD q)^[d] cfg.topState) = none →
      streak.val + d ≤ Fintype.card (LRkState G k) →
      (isP2 = true → rest = []) →
      cfg.input = buf.val ++ rest →
      ∃ n : ℕ, (lrkToDPDA G k).runSteps n
        ⟨mkReady G k isP2 buf streak, srStackToDPDA cfg.stack, rest⟩ =
        some (lrkToDPDA G k).acceptCfg := by
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ _ _ h; simp [runLRkParserFuel] at h
  | succ f ih =>
      intro cfg tr isP2 buf streak rest d hinv hrun hzn hsd hp2 hinp
      suffices hready : ∀ (isP2' : Bool) (buf' : Lookahead k T) (streak' : LRkStreak G k) (rest' : List T),
          streak'.val + d ≤ Fintype.card (LRkState G k) →
          (isP2' = true → rest' = []) →
          (isP2' = false → buf'.val.length = k) →
          cfg.input = buf'.val ++ rest' →
          ∃ n : ℕ, (lrkToDPDA G k).runSteps n
            ⟨mkReady G k isP2' buf' streak', srStackToDPDA cfg.stack, rest'⟩ =
            some (lrkToDPDA G k).acceptCfg by
        cases isP2 with
        | true => exact hready true buf streak rest hsd hp2 (by simp) hinp
        | false =>
            have hfill : ∀ (gap : ℕ) (b0 : Lookahead k T) (st0 : LRkStreak G k) (r0 : List T),
                k - b0.val.length = gap → st0.val + d ≤ Fintype.card (LRkState G k) →
                cfg.input = b0.val ++ r0 →
                ∃ n : ℕ, (lrkToDPDA G k).runSteps n
                  ⟨mkReady G k false b0 st0, srStackToDPDA cfg.stack, r0⟩ =
                  some (lrkToDPDA G k).acceptCfg := by
              intro gap; induction gap with
              | zero =>
                  intro b0 st0 r0 hgap hst0 hi0
                  exact hready false b0 st0 r0 hst0 (by simp)
                    (fun _ => Nat.le_antisymm b0.property (by omega)) hi0
              | succ g ihg =>
                  intro b0 st0 r0 hgap hst0 hi0
                  have hlt : b0.val.length < k := by omega
                  rcases srStackToDPDA_head cfg with ⟨tl, hhd⟩
                  cases r0 with
                  | nil =>
                      have hstep : (lrkToDPDA G k).stepCfg
                          ⟨mkReady G k false b0 st0, srStackToDPDA cfg.stack, []⟩ =
                          some ⟨mkReady G k true b0 (zeroStreak G k), srStackToDPDA cfg.stack, []⟩ := by
                        rw [hhd]; simp [mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1, hlt]
                      rcases hready true b0 (zeroStreak G k) [] (by dsimp only [zeroStreak]; omega)
                        (fun _ => rfl) (by simp) hi0 with ⟨n, hn⟩
                      exact ⟨n + 1, by rw [KnuthDPDA.runSteps, hstep]; exact hn⟩
                  | cons a r0' =>
                      have hstep : (lrkToDPDA G k).stepCfg
                          ⟨mkReady G k false b0 st0, srStackToDPDA cfg.stack, a :: r0'⟩ =
                          some ⟨mkReady G k false (snocBuf b0 a hlt) (zeroStreak G k),
                            srStackToDPDA cfg.stack, r0'⟩ := by
                        rw [hhd]; simp [mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1, hlt]
                      rcases ihg (snocBuf b0 a hlt) (zeroStreak G k) r0'
                        (by simp [snocBuf]; omega) (by dsimp only [zeroStreak]; omega)
                        (by simpa [snocBuf, List.append_assoc] using hi0) with ⟨n, hn⟩
                      exact ⟨n + 1, by rw [KnuthDPDA.runSteps, hstep]; exact hn⟩
            exact hfill (k - buf.val.length) buf streak rest rfl hsd hinp
      intro isP2' buf' streak' rest' hsd' hp2' hlen' hi'
      rcases srStackToDPDA_head cfg with ⟨stk_tl, hstk_hd⟩
      have hlook : toLookahead k cfg.input = buf' := by
        cases isP2' with
        | false => rw [hi']; exact toLookahead_append_of_len_eq buf' rest' (hlen' rfl)
        | true => rw [hi', hp2' rfl, List.append_nil]; exact toLookahead_self buf'
      simp only [runLRkParserFuel] at hrun
      dsimp only [srStep] at hrun
      cases hact : lrkAction G k cfg.topState cfg.input with
      | error => rw [hact] at hrun; cases hrun
      | accept =>
          have hcond : lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = [] := by
            unfold lrkAction at hact
            by_cases hc : lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = []
            · exact hc
            · simp only [hc, ↓reduceIte] at hact
              cases hf : (List.finRange G.prods.length).find? _ with
              | some _ => rw [hf] at hact; cases hact
              | none =>
                  rw [hf] at hact
                  cases hi : cfg.input with
                  | nil => rw [hi] at hact; cases hact
                  | cons _ _ => rw [hi] at hact; dsimp only at hact; split_ifs at hact
          rw [hcond.2] at hi'
          rcases List.append_eq_nil_iff.mp hi'.symm with ⟨hb0, hr0⟩
          subst hr0
          cases isP2' with
          | true =>
              have hstep1 : (lrkToDPDA G k).stepCfg
                  ⟨mkReady G k true buf' streak', srStackToDPDA cfg.stack, []⟩ =
                  some ⟨.inr p2Drain, stk_tl, []⟩ := by
                rw [hstk_hd]; simp [mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep2, hcond.1, hb0]
              exact ⟨stk_tl.length + 1, by rw [KnuthDPDA.runSteps, hstep1]; exact lrkToDPDA_drain_steps G k stk_tl⟩
          | false =>
              have hnlt : ¬ buf'.val.length < k := by have := hlen' rfl; omega
              have hfind_none : findComplete G k cfg.topState buf' = none := by
                cases hf : findComplete G k cfg.topState buf' with
                | none => rfl
                | some idx =>
                    exfalso; unfold findComplete at hf
                    have hp := List.find?_some hf
                    exact no_accept_when_complete hLR hinv (of_decide_eq_true hp) ⟨hcond.1, hb0⟩
              have hstep1 : (lrkToDPDA G k).stepCfg
                  ⟨mkReady G k false buf' streak', srStackToDPDA cfg.stack, []⟩ =
                  some ⟨mkReady G k true (emptyLookahead k) (zeroStreak G k),
                    srStackToDPDA cfg.stack, []⟩ := by
                rcases buf' with ⟨bval, hbl⟩; dsimp only at hb0 hnlt hfind_none; subst hb0
                have h0k : ¬ (0 : ℕ) < k := by simpa using hnlt
                rw [hstk_hd]
                simp [mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1, h0k, hfind_none]
              have hstep2 : (lrkToDPDA G k).stepCfg
                  ⟨mkReady G k true (emptyLookahead k) (zeroStreak G k),
                    srStackToDPDA cfg.stack, []⟩ = some ⟨.inr p2Drain, stk_tl, []⟩ := by
                rw [hstk_hd]; simp [mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep2, emptyLookahead, hcond.1]
              refine ⟨1 + (1 + stk_tl.length), ?_⟩
              exact (lrkToDPDA G k).runSteps_add 1 (1 + stk_tl.length) _ _ _
                (by rw [KnuthDPDA.runSteps, hstep1]; rfl)
                ((lrkToDPDA G k).runSteps_add 1 stk_tl.length _ _ _
                  (by rw [KnuthDPDA.runSteps, hstep2]; rfl) (lrkToDPDA_drain_steps G k stk_tl))
      | shift =>
          rw [hact] at hrun
          cases hinp_c : cfg.input with
          | nil => rw [hinp_c] at hrun; cases hrun
          | cons a inp_rest =>
              rw [hinp_c] at hrun
              have hsh_info : findComplete G k cfg.topState buf' = none ∧
                  (gotoK G k cfg.topState (.tm a)).Nonempty := by
                unfold lrkAction at hact
                have hna : ¬ (lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = []) := by rw [hinp_c]; simp
                simp only [hna, ↓reduceIte, hlook] at hact
                cases hf : findComplete G k cfg.topState buf' with
                | some _ => unfold findComplete at hf; rw [hf] at hact; cases hact
                | none =>
                    unfold findComplete at hf; rw [hf] at hact; rw [hinp_c] at hact; dsimp only at hact
                    by_cases hne : (gotoK G k cfg.topState (.tm a)).Nonempty
                    · exact ⟨rfl, hne⟩
                    · simp only [hne, ↓reduceIte] at hact; cases hact
              let cfg' : SRConfig G k := ⟨(.tm a, gotoK G k cfg.topState (.tm a)) :: cfg.stack, inp_rest, cfg.trace⟩
              have hinv' : StackValid G k cfg'.stack := sr_shift_stackValid hinv a
              rcases accepting_zeroRed_chain_lt G k hrun with ⟨d', hd'_le, hzn'⟩
              have hstk' : gotoK G k cfg.topState (.tm a) :: cfg.topState :: stk_tl = srStackToDPDA cfg'.stack := by
                rw [← hstk_hd]; simp [cfg', srStackToDPDA]
              rcases buf' with ⟨bval, hbl⟩
              cases bval with
              | nil =>
                  cases isP2' with
                  | true =>
                      have hr0 := hp2' rfl; subst hr0; dsimp only at hi'; rw [hinp_c] at hi'; cases hi'
                  | false =>
                      have h0k : ¬ (0 : ℕ) < k := by
                        have hlen0 := hlen' rfl; simp only [List.length_nil] at hlen0; omega
                      dsimp only at hi' hsh_info; rw [List.nil_append, hinp_c] at hi'
                      have hstep : (lrkToDPDA G k).stepCfg
                          ⟨mkReady G k false ⟨[], hbl⟩ streak', srStackToDPDA cfg.stack, rest'⟩ =
                          some ⟨mkReady G k false (emptyLookahead k) (zeroStreak G k),
                            srStackToDPDA cfg'.stack, inp_rest⟩ := by
                        rw [← hi', hstk_hd, ← hstk']
                        simp [mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1, h0k, hsh_info.1, hsh_info.2]
                      rcases ih cfg' tr false (emptyLookahead k) (zeroStreak G k) inp_rest d' hinv' hrun
                        hzn' (by dsimp only [zeroStreak]; omega) (by simp) rfl with ⟨n, hn⟩
                      exact ⟨n + 1, by rw [KnuthDPDA.runSteps, hstep]; exact hn⟩
              | cons b brest =>
                  dsimp only at hi' hsh_info
                  rw [List.cons_append, hinp_c, List.cons.injEq] at hi'
                  rcases hi' with ⟨rfl, hrest_eq⟩
                  have hbrest_le : brest.length ≤ k := by simp at hbl; omega
                  have hstep : (lrkToDPDA G k).stepCfg
                      ⟨mkReady G k isP2' ⟨a :: brest, hbl⟩ streak', srStackToDPDA cfg.stack, rest'⟩ =
                      some ⟨mkReady G k isP2' ⟨brest, hbrest_le⟩ (zeroStreak G k),
                        srStackToDPDA cfg'.stack, rest'⟩ := by
                    cases isP2' with
                    | false =>
                        have hnlt : ¬ brest.length + 1 < k := by
                          have := hlen' rfl; simp only [List.length_cons] at this; omega
                        rw [hstk_hd, ← hstk']
                        simp [mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1, hnlt, hsh_info.1, hsh_info.2]
                    | true =>
                        have hr0 := hp2' rfl; subst hr0
                        rw [hstk_hd, ← hstk']
                        simp [mkReady, KnuthDPDA.stepCfg, lrkToDPDA, lrkStep2, hsh_info.1, hsh_info.2]
                  rcases ih cfg' tr isP2' ⟨brest, hbrest_le⟩ (zeroStreak G k) rest' d' hinv' hrun
                    hzn' (by dsimp only [zeroStreak]; omega) hp2' (by simp [cfg', hrest_eq]) with ⟨n, hn⟩
                  exact ⟨n + 1, by rw [KnuthDPDA.runSteps, hstep]; exact hn⟩
      | reduce idx =>
          rw [hact] at hrun
          have hred_info : findComplete G k cfg.topState buf' = some idx ∧
              ¬ (lrkAcceptItem G k ∈ cfg.topState ∧ buf'.val = []) := by
            unfold lrkAction at hact
            by_cases hc : lrkAcceptItem G k ∈ cfg.topState ∧ cfg.input = []
            · simp [hc] at hact
            · simp only [hc, ↓reduceIte, hlook] at hact
              cases hf : findComplete G k cfg.topState buf' with
              | none =>
                  unfold findComplete at hf; rw [hf] at hact
                  cases hi : cfg.input with
                  | nil => rw [hi] at hact; cases hact
                  | cons _ _ => rw [hi] at hact; dsimp only at hact; split_ifs at hact
              | some j =>
                  have hf' := hf; unfold findComplete at hf'; rw [hf'] at hact
                  have hj : j = idx := LRAction.reduce.inj hact; subst j
                  have hp := List.find?_some hf'
                  exact ⟨rfl, no_accept_when_complete hLR hinv (of_decide_eq_true hp)⟩
          have hcomp : lrkCompleteItem G k idx buf' ∈ cfg.topState := by
            have hf := hred_info.1; unfold findComplete at hf
            have hp := List.find?_some hf; exact of_decide_eq_true hp
          have hm0_ok : (G.prods[idx]).rhs.length = 0 → streak'.val < Fintype.card (LRkState G k) := by
            intro hm0
            have hzn_step : zeroRedNext G k cfg.input cfg.topState =
                some (gotoK G k cfg.topState (.nt (some (G.prods[idx]).lhs))) := by
              rw [zeroRedNext, hact]; simp only [hm0, ↓reduceIte]
            cases d with
            | zero => simp [hzn_step] at hzn
            | succ _ => omega
          have hstep_out : ∀ tl, srStackToDPDA cfg.stack = cfg.topState :: tl →
              (lrkToDPDA G k).stepCfg ⟨mkReady G k isP2' buf' streak', cfg.topState :: tl, rest'⟩ =
                let m := (G.prods[idx]).rhs.length
                if m = 0 then
                  if hs : streak'.val < Fintype.card (LRkState G k) then
                    some ⟨mkReady G k isP2' buf' ⟨streak'.val + 1, by omega⟩,
                      gotoK G k cfg.topState (.nt (some (G.prods[idx]).lhs)) :: cfg.topState :: tl, rest'⟩
                  else none
                else if m = 1 then some ⟨mkPush G k isP2' buf' idx, tl, rest'⟩
                else
                  some ⟨mkPop G k isP2' buf' idx ⟨m - 2, by have := rhs_le_maxRhsLen_local G idx; omega⟩,
                    tl, rest'⟩ := by
            intro tl _
            cases isP2' with
            | false =>
                have hnlt : ¬ buf'.val.length < k := by have := hlen' rfl; omega
                simp only [mkReady, mkPush, mkPop, Bool.false_eq_true, ↓reduceIte,
                  KnuthDPDA.stepCfg, lrkToDPDA, lrkStep1, hnlt, ↓reduceDIte, hred_info.1]
                split_ifs <;> rfl
            | true =>
                have hr0 := hp2' rfl; subst hr0
                simp only [mkReady, mkPush, mkPop, ↓reduceIte, KnuthDPDA.stepCfg, lrkToDPDA,
                  lrkStep2, hred_info.2, hred_info.1]
                split_ifs <;> rfl
          rcases lrkToDPDA_reduce_fwd G k isP2' cfg buf' streak' rest' idx hinv hcomp hp2'
            hstep_out hm0_ok with ⟨steps, st', hst_eq, hsteps⟩
          let p := G.prods[idx]
          let popped := cfg.stack.drop p.rhs.length
          let qPrev := match popped with | [] => lrkStartState G k | (_, q0) :: _ => q0
          let lhsSym : Sym (Option N) T := .nt (some p.lhs)
          let cfg' : SRConfig G k := ⟨(lhsSym, gotoK G k qPrev lhsSym) :: popped, cfg.input, idx :: cfg.trace⟩
          have hinv' : StackValid G k cfg'.stack := sr_reduce_stackValid hinv idx
          by_cases hm0 : p.rhs.length = 0
          · have hm0' : (G.prods[idx]).rhs.length = 0 := hm0
            simp only [hm0', ↓reduceIte] at hst_eq
            have hzn_step : zeroRedNext G k cfg.input cfg.topState =
                some (gotoK G k cfg.topState lhsSym) := by
              rw [zeroRedNext, hact]; simp only [hm0', ↓reduceIte, lhsSym, p]
            have hd_pos : 1 ≤ d := by cases d with | zero => simp [hzn_step] at hzn | succ _ => omega
            have hpop0 : popped = cfg.stack := by simp [popped, hm0]
            have hqp0 : qPrev = cfg.topState := by
              dsimp only [qPrev]; rw [hpop0]; cases h : cfg.stack <;> simp [SRConfig.topState, h]
            have htop' : cfg'.topState = (fun q => (zeroRedNext G k cfg.input q).getD q) cfg.topState := by
              change gotoK G k qPrev lhsSym = (zeroRedNext G k cfg.input cfg.topState).getD cfg.topState
              rw [hqp0, hzn_step]; rfl
            have hzn' : zeroRedNext G k cfg'.input
                ((fun q => (zeroRedNext G k cfg'.input q).getD q)^[d - 1] cfg'.topState) = none := by
              have hrew : d = (d - 1) + 1 := by omega
              rw [hrew, Function.iterate_succ_apply] at hzn
              change zeroRedNext G k cfg.input
                ((fun q => (zeroRedNext G k cfg.input q).getD q)^[d - 1] cfg'.topState) = none
              rwa [htop']
            rcases ih cfg' tr isP2' buf' st' rest' (d - 1) hinv' hrun hzn' (by omega) hp2' hi' with ⟨n, hn⟩
            exact ⟨steps + n, (lrkToDPDA G k).runSteps_add steps n _ _ _ hsteps hn⟩
          · have hm0' : (G.prods[idx]).rhs.length ≠ 0 := hm0
            simp only [hm0', ↓reduceIte] at hst_eq
            rcases accepting_zeroRed_chain_lt G k hrun with ⟨d', hd'_le, hzn'⟩
            rcases ih cfg' tr isP2' buf' st' rest' d' hinv' hrun hzn' (by omega) hp2' hi' with ⟨n, hn⟩
            exact ⟨steps + n, (lrkToDPDA G k).runSteps_add steps n _ _ _ hsteps hn⟩

/-- Exact language preservation for `lrkToDPDA`: for any `LR(k)` grammar `G`,
`(lrkToDPDA G k).language = language G`. -/
theorem lrkToDPDA_language (G : LRGrammar N T) (k : ℕ) (hLR : IsLRk G k) :
    (lrkToDPDA G k).language = language G := by
  ext w
  constructor
  · rintro ⟨n, hn⟩
    rcases lrkToDPDA_sound_aux G k hLR n false (srInit G k w) (emptyLookahead k) (zeroStreak G k) w
      trivial (by simp) rfl hn with ⟨fuel, tr, hacc⟩
    exact (runLRkParser_sound G k hacc).1
  · intro hw
    have hparse := ((knuth65_lr_parser_correct_and_linear G k hLR).1 w).mpr hw
    rcases Option.isSome_iff_exists.mp hparse with ⟨tr, htr⟩
    rcases accepting_zeroRed_chain_lt G k htr with ⟨d, hd_le, hzn⟩
    exact lrkToDPDA_complete_aux G k hLR (lrParserBudget G w) (srInit G k w) tr false
      (emptyLookahead k) (zeroStreak G k) w d trivial htr hzn
      (by dsimp only [zeroStreak]; omega) (by simp) rfl

/-- Every `LR(k)` language (for arbitrary `k : ℕ`) is a deterministic context-free language. -/
theorem lrk_subset_dcfl {k : ℕ} {L : Set (List T)} (hL : IsLRkLanguage k L) : IsDCFL L := by
  rcases hL with ⟨N, _, G, hLR, rfl⟩
  exact ⟨lrkToDPDA G k, lrkToDPDA_language G k hLR⟩

/-- **Flagship Theorem 2a (`knuth65_lr1_eq_dcfl` — Knuth 1965 Main Equivalence Theorem):**
Over any finite terminal alphabet `T`, the class of `LR(1)` languages equals the class `DCFL`
of deterministic context-free languages. -/
theorem knuth65_lr1_eq_dcfl {L : Set (List T)} : IsLR1Language L ↔ IsDCFL L :=
  ⟨lrk_subset_dcfl, dcfl_subset_lr1⟩

/-- **Flagship Theorem 2b (`knuth65_lrk_collapse` — Knuth 1965 `LR(k)` Hierarchy Collapse):**
For every finite alphabet `T` and every lookahead width `k ≥ 1`, every `LR(k)` language is
already an `LR(1)` language (and vice versa). -/
theorem knuth65_lrk_collapse {k : ℕ} (hk : 1 ≤ k) {L : Set (List T)} :
    IsLRkLanguage k L ↔ IsLR1Language L :=
  ⟨fun h => dcfl_subset_lr1 (lrk_subset_dcfl h), isLRkLanguage_mono hk⟩

end LRkToDPDA

/-! ## Section 5: Hierarchy Sharpness, Non-Closure, and Concrete `LR(1)` Witnesses -/

section SharpnessWitnesses

/-- Helper: inverting a handle of an augmented grammar `augment G` into either the augmented
start reduction `none → [some G.start]` (with `α = []`, `w = []`) or a lifted original rule. -/
private theorem augment_handle_cases {N T : Type} (G : LRGrammar N T)
    {α : List (Sym (Option N) T)} {p : ProdRule (Option N) T} {w : List T}
    (h : IsHandle (augment G) α p w) :
    (α = [] ∧ w = [] ∧ p = ⟨none, [.nt (some G.start)]⟩) ∨
    (∃ (α₀ : List (Sym N T)) (p₀ : ProdRule N T),
      α = liftSyms α₀ ∧ p = liftProd p₀ ∧ p₀ ∈ G.prods ∧
      RightmostDeriv G [.nt G.start] (α₀ ++ [.nt p₀.lhs] ++ ofTerminals w)) := by
  rcases h with ⟨hpm, hdm⟩
  by_cases hp0 : p.lhs = none
  · left
    have hpeq : p = ⟨none, [.nt (some G.start)]⟩ := by
      simp only [augment, List.mem_cons, List.mem_map] at hpm
      rcases hpm with rfl | ⟨p₀, _, rfl⟩
      · rfl
      · simp [liftProd] at hp0
    have hsent : α ++ [.nt p.lhs] ++ ofTerminals w = [.nt none] := by
      by_contra hne
      exact augment_not_none_mem_of_ne G hdm hne (by rw [hp0]; simp)
    have hlen := congrArg List.length hsent
    simp only [List.length_append, List.length_singleton, ofTerminals_length] at hlen
    exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega), hpeq⟩
  · right
    have hne : α ++ [.nt p.lhs] ++ ofTerminals w ≠ [.nt none] := by
      intro h0
      have hlen := congrArg List.length h0
      simp only [List.length_append, List.length_singleton, ofTerminals_length] at hlen
      have hα0 : α = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hw0 : w = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hα0 hw0
      simp only [List.nil_append, ofTerminals_nil, List.append_nil, List.cons.injEq,
        Sym.nt.injEq, and_true] at h0
      exact hp0 h0
    rcases unlift_augment_deriv hdm hne with ⟨v₀, hv₀, hdm0⟩
    simp only [augment, List.mem_cons, List.mem_map] at hpm
    rcases hpm with rfl | ⟨p₀, hp₀, rfl⟩
    · exact False.elim (hp0 rfl)
    · have hnotnone : Sym.nt (none : Option N) ∉ α := fun hm =>
        not_none_mem_liftSyms v₀ (hv₀ ▸ List.mem_append_left _ (List.mem_append_left _ hm))
      rcases exists_liftSyms_of_not_none hnotnone with ⟨α₀, hα₀⟩
      have hv₀_eq : v₀ = α₀ ++ [.nt p₀.lhs] ++ ofTerminals w := by
        apply liftSyms_injective
        rw [← hv₀, hα₀]
        simp [liftSyms, liftProd, liftSym, List.map_append, ← liftSyms_ofTerminals (N := N) w]
      exact ⟨α₀, p₀, hα₀, rfl, hp₀, hv₀_eq ▸ hdm0⟩

/-- Singleton grammar `S → a` over unary alphabet `Unit`. -/
def singleAGrammar : LRGrammar Unit Unit where
  start := ()
  prods := [⟨(), [.tm ()]⟩]

/-- Singleton grammar `S → a a` over unary alphabet `Unit`. -/
def doubleAGrammar : LRGrammar Unit Unit where
  start := ()
  prods := [⟨(), [.tm (), .tm ()]⟩]

/-- Prefix-violating finite grammar `S → a | a a` over unary alphabet `Unit`. -/
def prefixGrammar : LRGrammar Unit Unit where
  start := ()
  prods := [⟨(), [.tm ()]⟩, ⟨(), [.tm (), .tm ()]⟩]

/-- Helper: the rightmost nonterminal decomposition `u ++ [.nt A] ++ ofTerminals w` is unique. -/
private theorem rightmost_nt_unique_local {N T : Type} {u₁ u₂ : List (Sym N T)} {A₁ A₂ : N}
    {w₁ w₂ : List T}
    (h : u₁ ++ [.nt A₁] ++ ofTerminals w₁ = u₂ ++ [.nt A₂] ++ ofTerminals w₂) :
    u₁ = u₂ ∧ A₁ = A₂ ∧ w₁ = w₂ := by
  have hlen : u₁.length = u₂.length := by
    rcases lt_trichotomy u₁.length u₂.length with hlt | heq | hgt
    · exfalso
      have hdrop := congrArg (List.drop (u₁.length + 1)) h
      have hl1 : (u₁ ++ [Sym.nt A₁]).length = u₁.length + 1 := by simp
      rw [← hl1, List.drop_left, hl1] at hdrop
      have hle2 : u₁.length + 1 ≤ (u₂ ++ [Sym.nt A₂]).length := by simp; omega
      rw [List.drop_append_of_le_length hle2] at hdrop
      have hmem : Sym.nt A₂ ∈ (u₂ ++ [Sym.nt A₂]).drop (u₁.length + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨u₂.length - (u₁.length + 1), by simp; omega, ?_⟩
        rw [List.getElem_drop]
        have hidx : u₁.length + 1 + (u₂.length - (u₁.length + 1)) = u₂.length := by omega
        simp [hidx]
      exact not_nt_mem_ofTerminals A₂ w₁ (by rw [hdrop]; exact List.mem_append_left _ hmem)
    · exact heq
    · exfalso
      have hdrop := congrArg (List.drop (u₂.length + 1)) h.symm
      have hl2 : (u₂ ++ [Sym.nt A₂]).length = u₂.length + 1 := by simp
      rw [← hl2, List.drop_left, hl2] at hdrop
      have hle2 : u₂.length + 1 ≤ (u₁ ++ [Sym.nt A₁]).length := by simp; omega
      rw [List.drop_append_of_le_length hle2] at hdrop
      have hmem : Sym.nt A₁ ∈ (u₁ ++ [Sym.nt A₁]).drop (u₂.length + 1) := by
        rw [List.mem_iff_getElem]
        refine ⟨u₁.length - (u₂.length + 1), by simp; omega, ?_⟩
        rw [List.getElem_drop]
        have hidx : u₂.length + 1 + (u₁.length - (u₂.length + 1)) = u₁.length := by omega
        simp [hidx]
      exact not_nt_mem_ofTerminals A₁ w₂ (by rw [hdrop]; exact List.mem_append_left _ hmem)
  have h1 := List.append_inj (by simpa [List.append_assoc] using h) hlen
  rcases h1 with ⟨rfl, htail⟩
  simp only [List.cons.injEq] at htail
  exact ⟨rfl, Sym.nt.inj htail.1, ofTerminals_injective htail.2⟩

/-- Helper: any non-terminal sentential form of a grammar whose productions have all-terminal
RHSs must equal `[.nt G.start]`. -/
private theorem allTmRhs_deriv_nt_eq {N T : Type} {G : LRGrammar N T}
    (hall : ∀ pr ∈ G.prods, ∀ s ∈ pr.rhs, ∃ a : T, s = .tm a)
    {α : List (Sym N T)} {A : N} {w : List T}
    (hd : RightmostDeriv G [.nt G.start] (α ++ [.nt A] ++ ofTerminals w)) :
    α = [] ∧ A = G.start ∧ w = [] := by
  have to_ofTm : ∀ l : List (Sym N T), (∀ s ∈ l, ∃ a : T, s = .tm a) → ∃ u, l = ofTerminals u := by
    intro l; induction l with
    | nil => intro _; exact ⟨[], rfl⟩
    | cons s ts ih =>
        intro hs
        rcases hs s (by simp) with ⟨a, rfl⟩
        rcases ih (fun s' hs' => hs s' (by simp [hs'])) with ⟨u, hu⟩
        exact ⟨a :: u, by simp [ofTerminals, hu]⟩
  rcases rightmostDeriv_iff_exists_derivN.mp hd with ⟨n, hn⟩
  cases n with
  | zero =>
      generalize heq : α ++ [.nt A] ++ ofTerminals w = target at hn
      cases hn
      cases α with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          have hw0 : w = [] := by
            cases w with | nil => rfl | cons _ _ => simp [ofTerminals] at heq
          exact ⟨rfl, Sym.nt.inj heq.1, hw0⟩
      | cons _ _ => have := congrArg List.length heq; simp at this
  | succ m =>
      cases hn with
      | succ hst hrest =>
          rcases hst with ⟨pre, pr, suf, hpm, h1, rfl⟩
          cases pre with
          | nil =>
              simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1
              have hsuf0 : suf = [] := by
                cases suf with | nil => rfl | cons _ _ => simp [ofTerminals] at h1
              subst hsuf0
              rcases to_ofTm pr.rhs (hall pr hpm) with ⟨u, hu⟩
              simp only [List.nil_append, ofTerminals_nil, List.append_nil] at hrest
              rw [hu] at hrest
              have hterm := rightmostDeriv_ofTerminals_eq
                (rightmostDeriv_iff_exists_derivN.mpr ⟨m, hrest⟩)
              exact False.elim (not_nt_mem_ofTerminals A u (by rw [← hterm]; simp))
          | cons _ _ => have := congrArg List.length h1; simp at this

/-- `language singleAGrammar = {[()]}`. -/
theorem language_singleAGrammar : language singleAGrammar = {[()]} := by
  ext w; change RightmostDeriv singleAGrammar [.nt ()] (ofTerminals w) ↔ w = [()]
  constructor
  · intro hd
    rcases rightmostDeriv_iff_exists_derivN.mp hd with ⟨n, hn⟩
    cases n with
    | zero =>
        generalize heq : ofTerminals w = t at hn; cases hn
        exact False.elim (not_nt_mem_ofTerminals () w (by rw [heq]; simp))
    | succ m =>
        cases hn with
        | succ hst hrest =>
            rcases hst with ⟨pre, pr, suf, hpm, h1, rfl⟩
            cases pre with
            | nil =>
                simp only [singleAGrammar, List.mem_singleton] at hpm; subst hpm
                have hsuf0 : suf = [] := by
                  simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1
                  cases suf with | nil => rfl | cons _ _ => simp [ofTerminals] at h1
                subst hsuf0
                simp only [List.nil_append, ofTerminals_nil, List.append_nil] at hrest
                have h2 := rightmostDeriv_ofTerminals_eq (w := [()])
                  (rightmostDeriv_iff_exists_derivN.mpr ⟨m, hrest⟩)
                exact ofTerminals_injective h2
            | cons _ _ => have := congrArg List.length h1; simp at this
  · rintro rfl
    exact RightmostDeriv.single ⟨[], ⟨(), [.tm ()]⟩, [], by simp [singleAGrammar], rfl, rfl⟩

/-- `language doubleAGrammar = {[(), ()]}`. -/
theorem language_doubleAGrammar : language doubleAGrammar = {[(), ()]} := by
  ext w; change RightmostDeriv doubleAGrammar [.nt ()] (ofTerminals w) ↔ w = [(), ()]
  constructor
  · intro hd
    rcases rightmostDeriv_iff_exists_derivN.mp hd with ⟨n, hn⟩
    cases n with
    | zero =>
        generalize heq : ofTerminals w = t at hn; cases hn
        exact False.elim (not_nt_mem_ofTerminals () w (by rw [heq]; simp))
    | succ m =>
        cases hn with
        | succ hst hrest =>
            rcases hst with ⟨pre, pr, suf, hpm, h1, rfl⟩
            cases pre with
            | nil =>
                simp only [doubleAGrammar, List.mem_singleton] at hpm; subst hpm
                have hsuf0 : suf = [] := by
                  simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1
                  cases suf with | nil => rfl | cons _ _ => simp [ofTerminals] at h1
                subst hsuf0
                simp only [List.nil_append, ofTerminals_nil, List.append_nil] at hrest
                have h2 := rightmostDeriv_ofTerminals_eq (w := [(), ()])
                  (rightmostDeriv_iff_exists_derivN.mpr ⟨m, hrest⟩)
                exact ofTerminals_injective h2
            | cons _ _ => have := congrArg List.length h1; simp at this
  · rintro rfl
    exact RightmostDeriv.single
      ⟨[], ⟨(), [.tm (), .tm ()]⟩, [], by simp [doubleAGrammar], rfl, rfl⟩

/-- `language prefixGrammar = {[()], [(), ()]}` equals `language singleAGrammar ∪ language doubleAGrammar`. -/
theorem language_prefixGrammar :
    language prefixGrammar = language singleAGrammar ∪ language doubleAGrammar := by
  rw [language_singleAGrammar, language_doubleAGrammar]
  ext w; change RightmostDeriv prefixGrammar [.nt ()] (ofTerminals w) ↔ w = [()] ∨ w = [(), ()]
  constructor
  · intro hd
    rcases rightmostDeriv_iff_exists_derivN.mp hd with ⟨n, hn⟩
    cases n with
    | zero =>
        generalize heq : ofTerminals w = t at hn; cases hn
        exact False.elim (not_nt_mem_ofTerminals () w (by rw [heq]; simp))
    | succ m =>
        cases hn with
        | succ hst hrest =>
            rcases hst with ⟨pre, pr, suf, hpm, h1, rfl⟩
            cases pre with
            | nil =>
                have hsuf0 : suf = [] := by
                  simp only [List.nil_append, List.cons_append, List.cons.injEq] at h1
                  cases suf with | nil => rfl | cons _ _ => simp [ofTerminals] at h1
                subst hsuf0
                simp only [List.nil_append, ofTerminals_nil, List.append_nil] at hrest
                simp only [prefixGrammar, List.mem_cons, List.not_mem_nil, or_false] at hpm
                rcases hpm with rfl | rfl
                · left
                  exact ofTerminals_injective (rightmostDeriv_ofTerminals_eq (w := [()])
                    (rightmostDeriv_iff_exists_derivN.mpr ⟨m, hrest⟩))
                · right
                  exact ofTerminals_injective (rightmostDeriv_ofTerminals_eq (w := [(), ()])
                    (rightmostDeriv_iff_exists_derivN.mpr ⟨m, hrest⟩))
            | cons _ _ => have := congrArg List.length h1; simp at this
  · rintro (rfl | rfl)
    · exact RightmostDeriv.single ⟨[], ⟨(), [.tm ()]⟩, [], by simp [prefixGrammar], rfl, rfl⟩
    · exact RightmostDeriv.single
        ⟨[], ⟨(), [.tm (), .tm ()]⟩, [], by simp [prefixGrammar], rfl, rfl⟩

/-- `singleAGrammar` is `LR(0)`. -/
theorem singleAGrammar_isLR0 : IsLR0 singleAGrammar := by
  have hall : ∀ pr ∈ singleAGrammar.prods, ∀ s ∈ pr.rhs, ∃ a : Unit, s = .tm a := by
    intro pr hpm s hs; simp [singleAGrammar] at hpm; subst hpm; simp at hs; exact ⟨(), hs⟩
  intro α₁ α₂ p₁ p₂ w₁ w₂ y h₁ h₂ hEq _
  rcases augment_handle_cases singleAGrammar h₁ with ⟨rfl, rfl, rfl⟩ | ⟨α₁₀, p₁₀, rfl, rfl, hp₁₀, hd₁₀⟩
  · rcases augment_handle_cases singleAGrammar h₂ with ⟨rfl, rfl, rfl⟩ | ⟨α₂₀, p₂₀, rfl, rfl, hp₂₀, hd₂₀⟩
    · exact ⟨rfl, rfl⟩
    · rcases allTmRhs_deriv_nt_eq hall hd₂₀ with ⟨rfl, _, rfl⟩
      simp [singleAGrammar] at hp₂₀; subst hp₂₀; simp [liftSyms, liftProd, liftSym] at hEq
  · rcases allTmRhs_deriv_nt_eq hall hd₁₀ with ⟨rfl, _, rfl⟩
    simp [singleAGrammar] at hp₁₀; subst hp₁₀
    rcases augment_handle_cases singleAGrammar h₂ with ⟨rfl, rfl, rfl⟩ | ⟨α₂₀, p₂₀, rfl, rfl, hp₂₀, hd₂₀⟩
    · simp [liftSyms, liftProd, liftSym] at hEq
    · rcases allTmRhs_deriv_nt_eq hall hd₂₀ with ⟨rfl, _, rfl⟩
      simp [singleAGrammar] at hp₂₀; subst hp₂₀; exact ⟨rfl, rfl⟩

/-- `doubleAGrammar` is `LR(0)`. -/
theorem doubleAGrammar_isLR0 : IsLR0 doubleAGrammar := by
  have hall : ∀ pr ∈ doubleAGrammar.prods, ∀ s ∈ pr.rhs, ∃ a : Unit, s = .tm a := by
    intro pr hpm s hs; simp [doubleAGrammar] at hpm; subst hpm; simp at hs; exact ⟨(), hs⟩
  intro α₁ α₂ p₁ p₂ w₁ w₂ y h₁ h₂ hEq _
  rcases augment_handle_cases doubleAGrammar h₁ with ⟨rfl, rfl, rfl⟩ | ⟨α₁₀, p₁₀, rfl, rfl, hp₁₀, hd₁₀⟩
  · rcases augment_handle_cases doubleAGrammar h₂ with ⟨rfl, rfl, rfl⟩ | ⟨α₂₀, p₂₀, rfl, rfl, hp₂₀, hd₂₀⟩
    · exact ⟨rfl, rfl⟩
    · rcases allTmRhs_deriv_nt_eq hall hd₂₀ with ⟨rfl, _, rfl⟩
      simp [doubleAGrammar] at hp₂₀; subst hp₂₀; simp [liftSyms, liftProd, liftSym] at hEq
  · rcases allTmRhs_deriv_nt_eq hall hd₁₀ with ⟨rfl, _, rfl⟩
    simp [doubleAGrammar] at hp₁₀; subst hp₁₀
    rcases augment_handle_cases doubleAGrammar h₂ with ⟨rfl, rfl, rfl⟩ | ⟨α₂₀, p₂₀, rfl, rfl, hp₂₀, hd₂₀⟩
    · simp [liftSyms, liftProd, liftSym] at hEq
    · rcases allTmRhs_deriv_nt_eq hall hd₂₀ with ⟨rfl, _, rfl⟩
      simp [doubleAGrammar] at hp₂₀; subst hp₂₀; exact ⟨rfl, rfl⟩

/-- `prefixGrammar` (`S → a | a a`) is `LR(1)` (resolved by 1-token lookahead on `$` vs `a`). -/
theorem prefixGrammar_isLR1 : IsLR1 prefixGrammar := by
  have hall : ∀ pr ∈ prefixGrammar.prods, ∀ s ∈ pr.rhs, ∃ a : Unit, s = .tm a := by
    intro pr hpm s hs
    simp [prefixGrammar] at hpm
    rcases hpm with rfl | rfl <;> (simp at hs; exact ⟨(), hs⟩)
  intro α₁ α₂ p₁ p₂ w₁ w₂ y h₁ h₂ hEq hfk
  rcases augment_handle_cases prefixGrammar h₁ with ⟨rfl, rfl, rfl⟩ | ⟨α₁₀, p₁₀, rfl, rfl, hp₁₀, hd₁₀⟩
  · rcases augment_handle_cases prefixGrammar h₂ with ⟨rfl, rfl, rfl⟩ | ⟨α₂₀, p₂₀, rfl, rfl, hp₂₀, hd₂₀⟩
    · exact ⟨rfl, rfl⟩
    · rcases allTmRhs_deriv_nt_eq hall hd₂₀ with ⟨rfl, _, rfl⟩
      simp [prefixGrammar] at hp₂₀
      rcases hp₂₀ with rfl | rfl <;> simp [liftSyms, liftProd, liftSym] at hEq
  · rcases allTmRhs_deriv_nt_eq hall hd₁₀ with ⟨rfl, _, rfl⟩
    rcases augment_handle_cases prefixGrammar h₂ with ⟨rfl, rfl, rfl⟩ | ⟨α₂₀, p₂₀, rfl, rfl, hp₂₀, hd₂₀⟩
    · simp [prefixGrammar] at hp₁₀
      rcases hp₁₀ with rfl | rfl <;> simp [liftSyms, liftProd, liftSym] at hEq
    · rcases allTmRhs_deriv_nt_eq hall hd₂₀ with ⟨rfl, _, rfl⟩
      simp only [prefixGrammar, List.mem_cons, List.not_mem_nil, or_false] at hp₁₀ hp₂₀
      rcases hp₁₀ with rfl | rfl <;> rcases hp₂₀ with rfl | rfl
      · exact ⟨rfl, rfl⟩
      · cases y with
        | nil => simp [liftSyms, liftProd, liftSym, ofTerminals] at hEq
        | cons _ _ => simp [firstK] at hfk
      · have hlen := congrArg List.length hEq
        simp [liftSyms, liftProd, liftSym, ofTerminals] at hlen
      · exact ⟨rfl, rfl⟩

/-- `{[()], [(), ()]}` is NOT an `LR(0)` language (violates prefix-freeness). -/
theorem not_isLR0Language_prefix : ¬ IsLR0Language (language prefixGrammar) := by
  intro hLR0
  have h1 : [()] ∈ language prefixGrammar := by
    rw [language_prefixGrammar, language_singleAGrammar]; left; rfl
  have h2 : [()] ++ [()] ∈ language prefixGrammar := by
    rw [language_prefixGrammar, language_doubleAGrammar]; right; rfl
  have hnil := isLR0Language_prefix_free hLR0 h1 h2
  cases hnil

/-- Classic ambiguous expression grammar `S → S + S | a` (`false` = `a`, `true` = `+`). -/
def ambigExprGrammar : LRGrammar Unit Bool where
  start := ()
  prods := [⟨(), [.nt (), .tm true, .nt ()]⟩, ⟨(), [.tm false]⟩]

/-- `ambigExprGrammar` is ambiguous on `"a + a + a"`, hence NOT `LR(k)` for any `k : ℕ`. -/
theorem ambigExprGrammar_not_lrk : ∀ k : ℕ, ¬ IsLRk ambigExprGrammar k := by
  intro k hLR
  let r0 : ProdRule Unit Bool := ⟨(), [.nt (), .tm true, .nt ()]⟩
  let r1 : ProdRule Unit Bool := ⟨(), [.tm false]⟩
  have hr0 : r0 ∈ ambigExprGrammar.prods := by simp [ambigExprGrammar, r0]
  have hr1 : r1 ∈ ambigExprGrammar.prods := by simp [ambigExprGrammar, r1]
  let s1 : RMStep Unit Bool := ⟨[], r0, []⟩
  let s2 : RMStep Unit Bool := ⟨[.nt (), .tm true], r1, []⟩
  let s3 : RMStep Unit Bool := ⟨[], r0, [true, false]⟩
  let s4 : RMStep Unit Bool := ⟨[.nt (), .tm true], r1, [true, false]⟩
  let s5 : RMStep Unit Bool := ⟨[], r1, [true, false, true, false]⟩
  let s2' : RMStep Unit Bool := ⟨[.nt (), .tm true], r0, []⟩
  let s3' : RMStep Unit Bool := ⟨[.nt (), .tm true, .nt (), .tm true], r1, []⟩
  have ht1 : ValidRMTrace ambigExprGrammar [s1, s2, s3, s4, s5] [.nt ()]
      (ofTerminals [false, true, false, true, false]) :=
    ValidRMTrace.snoc s5 hr1 (ValidRMTrace.snoc s4 hr1 (ValidRMTrace.snoc s3 hr0
      (ValidRMTrace.snoc s2 hr1 (ValidRMTrace.snoc s1 hr0 (.nil _)))))
  have ht2 : ValidRMTrace ambigExprGrammar [s1, s2', s3', s4, s5] [.nt ()]
      (ofTerminals [false, true, false, true, false]) :=
    ValidRMTrace.snoc s5 hr1 (ValidRMTrace.snoc s4 hr1 (ValidRMTrace.snoc s3' hr1
      (ValidRMTrace.snoc s2' hr0 (ValidRMTrace.snoc s1 hr0 (.nil _)))))
  have heq := lrk_unambiguous hLR ht1 ht2
  have h12 : ([s1, s2, s3, s4, s5] : List (RMStep Unit Bool)) ≠ [s1, s2', s3', s4, s5] := by decide
  exact h12 heq

/-- Dyck-1 balanced-parentheses grammar `S → ( S ) S | ε` (`false` = `(`, `true` = `)`). -/
def dyck1Grammar : LRGrammar Unit Bool where
  start := ()
  prods := [⟨(), [.tm false, .nt (), .tm true, .nt ()]⟩, ⟨(), []⟩]

/-- Structural prefix invariant for rightmost sentential forms of `dyck1Grammar`:
every prefix to the left of the rightmost `S` is a concatenation of `[ ( ]` and `[ ( , S , ) ]`. -/
private inductive DyckPrefix : List (Sym Unit Bool) → Prop where
  | nil : DyckPrefix []
  | snocOpen {α} : DyckPrefix α → DyckPrefix (α ++ [.tm false])
  | snocPair {α} : DyckPrefix α → DyckPrefix (α ++ [.tm false, .nt (), .tm true])

private theorem dyckPrefix_no_close_nt {α : List (Sym Unit Bool)} (h : DyckPrefix α) :
    ∀ u v, α ≠ u ++ [.tm true, .nt ()] ++ v := by
  induction h with
  | nil => intro u v heq; have := congrArg List.length heq; simp at this
  | @snocOpen α hα ih =>
      intro u v heq
      cases hv : v.reverse with
      | nil =>
          have hv0 : v = [] := List.reverse_eq_nil_iff.mp hv
          subst hv0; have hlast := congrArg List.getLast? heq; simp at hlast
      | cons z zs =>
          have hv_eq : v = zs.reverse ++ [z] := by have := congrArg List.reverse hv; simpa using this
          have h1 : α ++ [.tm false] = (u ++ [.tm true, .nt ()] ++ zs.reverse) ++ [z] := by
            simpa [hv_eq, List.append_assoc] using heq
          exact ih u zs.reverse (List.append_inj_left' h1 rfl)
  | @snocPair α hα ih =>
      intro u v heq
      cases hv : v.reverse with
      | nil =>
          have hv0 : v = [] := List.reverse_eq_nil_iff.mp hv
          subst hv0; have hlast := congrArg List.getLast? heq; simp at hlast
      | cons z zs =>
          have hv_eq : v = zs.reverse ++ [z] := by have := congrArg List.reverse hv; simpa using this
          have h1 : (α ++ [.tm false, .nt ()]) ++ [.tm true] =
              (u ++ [.tm true, .nt ()] ++ zs.reverse) ++ [z] := by
            simpa [hv_eq, List.append_assoc] using heq
          have heq1 := List.append_inj_left' h1 rfl
          cases zs with
          | nil =>
              simp only [List.reverse_nil, List.append_nil] at heq1
              have h2 : (α ++ [.tm false]) ++ [.nt ()] = (u ++ [.tm true]) ++ [.nt ()] := by
                simpa [List.append_assoc] using heq1
              have h3 := List.append_inj_right' (List.append_inj_left' h2 rfl) rfl
              cases h3
          | cons z2 zs2 =>
              simp only [List.reverse_cons] at heq1
              have h2 : (α ++ [.tm false]) ++ [.nt ()] =
                  (u ++ [.tm true, .nt ()] ++ zs2.reverse) ++ [z2] := by
                simpa [List.append_assoc] using heq1
              have heq2 := List.append_inj_left' h2 rfl
              cases zs2 with
              | nil =>
                  simp only [List.reverse_nil, List.append_nil] at heq2
                  have h2' : α ++ [.tm false] = (u ++ [.tm true]) ++ [.nt ()] := by
                    simpa [List.append_assoc] using heq2
                  cases List.append_inj_right' h2' rfl
              | cons z3 zs3 =>
                  simp only [List.reverse_cons] at heq2
                  have h3 : α ++ [.tm false] =
                      (u ++ [.tm true, .nt ()] ++ zs3.reverse) ++ [z3] := by
                    simpa [List.append_assoc] using heq2
                  exact ih u zs3.reverse (List.append_inj_left' h3 rfl)

private theorem dyckPrefix_no_head_nt {α : List (Sym Unit Bool)} (h : DyckPrefix α) :
    α.head? ≠ some (.nt ()) := by
  induction h with
  | nil => simp
  | @snocOpen β _ ih => cases β with | nil => simp | cons _ _ => simpa using ih
  | @snocPair β _ ih => cases β with | nil => simp | cons _ _ => simpa using ih

private theorem dyckPrefix_tail_starts_open {α₁ α₂ : List (Sym Unit Bool)}
    (h₁ : DyckPrefix α₁) (h₂ : DyckPrefix α₂) {t : List Bool} (ht : t ≠ [])
    (heq : α₂ = α₁ ++ ofTerminals t) : ∃ t', t = false :: t' := by
  have hgen : ∀ (p q : List (Sym Unit Bool)), DyckPrefix p → DyckPrefix q →
      ∀ (u : List Bool), u ≠ [] → q = p ++ ofTerminals u → ∃ u', u = false :: u' := by
    intro p q hp hq
    induction hq generalizing p with
    | nil =>
        intro u hu heq'
        have := congrArg List.length heq'
        cases u with | nil => exact False.elim (hu rfl) | cons _ _ => simp [ofTerminals] at this
    | @snocOpen q' hq' ih =>
        intro u hu heq'
        cases hu_rev : u.reverse with
        | nil => exact False.elim (hu (List.reverse_eq_nil_iff.mp hu_rev))
        | cons b bs =>
            have hu_eq : u = bs.reverse ++ [b] := by have := congrArg List.reverse hu_rev; simpa using this
            have h1 : q' ++ [.tm false] = (p ++ ofTerminals bs.reverse) ++ [.tm b] := by
              simpa [hu_eq, ofTerminals_append, ofTerminals, List.append_assoc] using heq'
            have heq_pre := List.append_inj_left' h1 rfl
            have hb_eq := List.append_inj_right' h1 rfl
            have hb : b = false := by simpa using hb_eq.symm
            subst hb
            cases hbs : bs.reverse with
            | nil => exact ⟨[], by simpa [hbs] using hu_eq⟩
            | cons c cs =>
                rcases ih p hp (c :: cs) (by simp) (by rwa [hbs] at heq_pre) with ⟨u', hu'⟩
                have hc : c = false := (List.cons.inj hu').1
                subst hc
                exact ⟨cs ++ [false], by simpa [hbs] using hu_eq⟩
    | @snocPair q' hq' ih =>
        intro u hu heq'
        cases hu_rev : u.reverse with
        | nil => exact False.elim (hu (List.reverse_eq_nil_iff.mp hu_rev))
        | cons b bs =>
            have hu_eq : u = bs.reverse ++ [b] := by have := congrArg List.reverse hu_rev; simpa using this
            have h1 : (q' ++ [.tm false, .nt ()]) ++ [.tm true] =
                (p ++ ofTerminals bs.reverse) ++ [.tm b] := by
              simpa [hu_eq, ofTerminals_append, ofTerminals, List.append_assoc] using heq'
            have heq1 := List.append_inj_left' h1 rfl
            cases bs with
            | nil =>
                simp only [List.reverse_nil, ofTerminals_nil, List.append_nil] at heq1
                have hno_end : ∀ s, DyckPrefix s → ∀ r, s ≠ r ++ [.nt ()] := by
                  intro s hs r hbad; cases hs with
                  | nil => have := congrArg List.length hbad; simp at this
                  | snocOpen _ => cases List.append_inj_right' hbad rfl
                  | @snocPair s' _ =>
                      have h' : (s' ++ [.tm false, .nt ()]) ++ [.tm true] = r ++ [.nt ()] := by
                        simpa [List.append_assoc] using hbad
                      cases List.append_inj_right' h' rfl
                exact False.elim (hno_end p hp (q' ++ [.tm false]) (by simpa [List.append_assoc] using heq1.symm))
            | cons b2 bs2 =>
                have h2 : (q' ++ [.tm false]) ++ [.nt ()] =
                    (p ++ ofTerminals bs2.reverse) ++ [.tm b2] := by
                  simpa [List.reverse_cons, ofTerminals_append, ofTerminals, List.append_assoc] using heq1
                cases List.append_inj_right' h2 rfl
  exact hgen α₁ α₂ h₁ h₂ t ht heq

private theorem dyckPrefix_pop_last_nt {α : List (Sym Unit Bool)} (h : DyckPrefix α) :
    (∃ w : List Bool, α = ofTerminals w) ∨
    (∃ α' : List (Sym Unit Bool), ∃ w : List Bool,
      DyckPrefix α' ∧ α = α' ++ [.nt ()] ++ ofTerminals (true :: w)) := by
  induction h with
  | nil => left; exact ⟨[], rfl⟩
  | @snocOpen α hα ih =>
      rcases ih with ⟨w, rfl⟩ | ⟨α', w, hα', rfl⟩
      · left; exact ⟨w ++ [false], by simp [ofTerminals]⟩
      · right; refine ⟨α', w ++ [false], hα', ?_⟩
        simp [ofTerminals, List.append_assoc]
  | @snocPair α hα _ =>
      right
      refine ⟨α ++ [.tm false], [], .snocOpen hα, ?_⟩
      simp [ofTerminals, List.append_assoc]

private theorem dyck1_rm_invariant {γ : List (Sym Unit Bool)}
    (hd : RightmostDeriv dyck1Grammar [.nt ()] γ) :
    (∃ w : List Bool, γ = ofTerminals w) ∨
    (∃ α w, DyckPrefix α ∧ (w = [] ∨ ∃ w', w = true :: w') ∧
      γ = α ++ [.nt ()] ++ ofTerminals w) := by
  induction hd with
  | refl => right; exact ⟨[], [], .nil, Or.inl rfl, rfl⟩
  | @snoc u v _ hstep ih =>
      rcases hstep with ⟨pre, pr, suf, hpm, heq, rfl⟩
      rcases ih with ⟨w, hw⟩ | ⟨α, w, hα, hfol, hγ⟩
      · exfalso; rw [hw] at heq
        exact not_nt_mem_ofTerminals () w (by rw [heq]; simp)
      · have h1 : α ++ [.nt ()] ++ ofTerminals w = pre ++ [.nt ()] ++ ofTerminals suf := by
          simpa [heq] using hγ.symm
        rcases rightmost_nt_unique_local h1 with ⟨rfl, _, rfl⟩
        simp only [dyck1Grammar, List.mem_cons, List.not_mem_nil, or_false] at hpm
        rcases hpm with rfl | rfl
        · right
          refine ⟨α ++ [.tm false, .nt (), .tm true], w, .snocPair hα, hfol, ?_⟩
          simp [List.append_assoc]
        · rcases dyckPrefix_pop_last_nt hα with ⟨u0, rfl⟩ | ⟨α', u0, hα', rfl⟩
          · left; exact ⟨u0 ++ w, by simp [ofTerminals_append]⟩
          · right
            refine ⟨α', true :: (u0 ++ w), hα', Or.inr ⟨u0 ++ w, rfl⟩, ?_⟩
            simp [ofTerminals, List.append_assoc]

/-- `dyck1Grammar` (`S → ( S ) S | ε`) is `LR(1)`. -/
theorem dyck1Grammar_isLR1 : IsLR1 dyck1Grammar := by
  have hinv_handle : ∀ {α₀ : List (Sym Unit Bool)} {p₀ : ProdRule Unit Bool} {w : List Bool},
      p₀ ∈ dyck1Grammar.prods →
      RightmostDeriv dyck1Grammar [.nt ()] (α₀ ++ [.nt p₀.lhs] ++ ofTerminals w) →
      DyckPrefix α₀ ∧ (w = [] ∨ ∃ w', w = true :: w') := by
    intro α₀ p₀ w _ hd
    rcases dyck1_rm_invariant hd with ⟨u, hu⟩ | ⟨α, w', hα, hfol, hγ⟩
    · exact False.elim (not_nt_mem_ofTerminals () u (by rw [← hu]; simp))
    · rcases rightmost_nt_unique_local hγ with ⟨rfl, _, rfl⟩
      exact ⟨hα, hfol⟩
  intro α₁ α₂ p₁ p₂ w₁ w₂ y h₁ h₂ hEq hfk
  rcases augment_handle_cases dyck1Grammar h₁ with ⟨rfl, rfl, rfl⟩ | ⟨α₁₀, p₁₀, rfl, rfl, hp₁₀, hd₁₀⟩
  · rcases augment_handle_cases dyck1Grammar h₂ with ⟨rfl, rfl, rfl⟩ | ⟨α₂₀, p₂₀, rfl, rfl, hp₂₀, hd₂₀⟩
    · exact ⟨rfl, rfl⟩
    · exfalso
      rcases hinv_handle hp₂₀ hd₂₀ with ⟨hα₂, _⟩
      have hEq₀ : [.nt ()] ++ ofTerminals y = α₂₀ ++ p₂₀.rhs ++ ofTerminals w₂ := by
        apply liftSyms_injective
        simpa [dyck1Grammar, liftSyms, liftProd, liftSym, List.map_append,
          ← liftSyms_ofTerminals (N := Unit)] using hEq
      have hy0 : y = [] := by cases y with | nil => rfl | cons _ _ => simp [firstK] at hfk
      subst hy0
      simp only [ofTerminals_nil, List.append_nil] at hEq₀
      simp only [dyck1Grammar, List.mem_cons, List.not_mem_nil, or_false] at hp₂₀
      rcases hp₂₀ with rfl | rfl
      · have := congrArg List.length hEq₀; simp at this; omega
      · cases α₂₀ with
        | nil =>
            simp only [List.nil_append] at hEq₀
            exact not_nt_mem_ofTerminals () w₂ (by rw [← hEq₀]; simp)
        | cons s rest =>
            have hhead : s = .nt () := (List.cons.inj hEq₀.symm).1
            exact dyckPrefix_no_head_nt hα₂ (by simp [hhead])
  · rcases hinv_handle hp₁₀ hd₁₀ with ⟨hα₁, hfol₁⟩
    rcases augment_handle_cases dyck1Grammar h₂ with ⟨rfl, rfl, rfl⟩ | ⟨α₂₀, p₂₀, rfl, rfl, hp₂₀, hd₂₀⟩
    · exfalso
      have hEq₀ : α₁₀ ++ p₁₀.rhs ++ ofTerminals y = [.nt ()] := by
        apply liftSyms_injective
        simpa [dyck1Grammar, liftSyms, liftProd, liftSym, List.map_append,
          ← liftSyms_ofTerminals (N := Unit)] using hEq
      simp only [dyck1Grammar, List.mem_cons, List.not_mem_nil, or_false] at hp₁₀
      rcases hp₁₀ with rfl | rfl
      · have := congrArg List.length hEq₀; simp at this; omega
      · cases α₁₀ with
        | nil =>
            simp only [List.nil_append] at hEq₀
            exact not_nt_mem_ofTerminals () y (by rw [hEq₀]; simp)
        | cons s rest =>
            have hhead : s = .nt () := (List.cons.inj hEq₀).1
            exact dyckPrefix_no_head_nt hα₁ (by simp [hhead])
    · rcases hinv_handle hp₂₀ hd₂₀ with ⟨hα₂, hfol₂⟩
      have hEq₀ : α₁₀ ++ p₁₀.rhs ++ ofTerminals y = α₂₀ ++ p₂₀.rhs ++ ofTerminals w₂ := by
        apply liftSyms_injective
        simpa [liftSyms, liftProd, liftSym, List.map_append, ← liftSyms_ofTerminals (N := Unit)] using hEq
      simp only [dyck1Grammar, List.mem_cons, List.not_mem_nil, or_false] at hp₁₀ hp₂₀
      rcases hp₁₀ with rfl | rfl <;> rcases hp₂₀ with rfl | rfl
      · have h1 : (α₁₀ ++ [.tm false, .nt (), .tm true]) ++ [.nt ()] ++ ofTerminals y =
            (α₂₀ ++ [.tm false, .nt (), .tm true]) ++ [.nt ()] ++ ofTerminals w₂ := by
          simpa [List.append_assoc] using hEq₀
        have hpre := (rightmost_nt_unique_local h1).1
        have hαeq := List.append_inj_left' hpre rfl
        exact ⟨congrArg liftSyms hαeq, rfl⟩
      · exfalso
        let rhs0 : List (Sym Unit Bool) := [.tm false, .nt (), .tm true, .nt ()]
        have hle : (α₁₀ ++ rhs0).length ≤ α₂₀.length := by
          by_contra hgt
          have hlt : α₂₀.length < (α₁₀ ++ rhs0).length := by omega
          have hdrop := congrArg (List.drop α₂₀.length) hEq₀
          rw [List.append_nil, List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hlt)] at hdrop
          have hmem_nt : Sym.nt () ∈ (α₁₀ ++ rhs0).drop α₂₀.length := by
            rw [List.mem_iff_getElem]
            refine ⟨α₁₀.length + 3 - α₂₀.length, by simp [rhs0] at hlt ⊢; omega, ?_⟩
            rw [List.getElem_drop]
            have hidx : α₂₀.length + (α₁₀.length + 3 - α₂₀.length) = α₁₀.length + 3 := by
              simp [rhs0] at hlt; omega
            simp only [hidx]; rw [List.getElem_append_right (by omega)]; simp [rhs0]
          exact not_nt_mem_ofTerminals () w₂ (by rw [← hdrop]; exact List.mem_append_left _ hmem_nt)
        have htake := congrArg (List.take (α₁₀ ++ rhs0).length) hEq₀
        rw [List.append_nil, List.take_left, List.take_append_of_le_length hle] at htake
        have hα2_split : α₂₀ = (α₁₀ ++ [.tm false, .nt ()]) ++ [.tm true, .nt ()] ++
            α₂₀.drop (α₁₀ ++ rhs0).length := by
          have hd' := List.take_append_drop (α₁₀ ++ rhs0).length α₂₀
          rw [← htake] at hd'
          simpa [rhs0, List.append_assoc] using hd'.symm
        exact dyckPrefix_no_close_nt hα₂ _ _ hα2_split
      · exfalso
        let rhs0 : List (Sym Unit Bool) := [.tm false, .nt (), .tm true, .nt ()]
        have hle : (α₂₀ ++ rhs0).length ≤ α₁₀.length := by
          by_contra hgt
          have hlt : α₁₀.length < (α₂₀ ++ rhs0).length := by omega
          have hdrop := congrArg (List.drop α₁₀.length) hEq₀.symm
          rw [List.append_nil, List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hlt)] at hdrop
          have hmem_nt : Sym.nt () ∈ (α₂₀ ++ rhs0).drop α₁₀.length := by
            rw [List.mem_iff_getElem]
            refine ⟨α₂₀.length + 3 - α₁₀.length, by simp [rhs0] at hlt ⊢; omega, ?_⟩
            rw [List.getElem_drop]
            have hidx : α₁₀.length + (α₂₀.length + 3 - α₁₀.length) = α₂₀.length + 3 := by
              simp [rhs0] at hlt; omega
            simp only [hidx]; rw [List.getElem_append_right (by omega)]; simp [rhs0]
          exact not_nt_mem_ofTerminals () y (by rw [← hdrop]; exact List.mem_append_left _ hmem_nt)
        have htake := congrArg (List.take (α₂₀ ++ rhs0).length) hEq₀.symm
        rw [List.append_nil, List.take_left, List.take_append_of_le_length hle] at htake
        have hα1_split : α₁₀ = (α₂₀ ++ [.tm false, .nt ()]) ++ [.tm true, .nt ()] ++
            α₁₀.drop (α₂₀ ++ rhs0).length := by
          have hd' := List.take_append_drop (α₂₀ ++ rhs0).length α₁₀
          rw [← htake] at hd'
          simpa [rhs0, List.append_assoc] using hd'.symm
        exact dyckPrefix_no_close_nt hα₁ _ _ hα1_split
      · simp only [List.append_nil] at hEq₀
        rcases lt_trichotomy α₁₀.length α₂₀.length with hlt | heq_len | hgt
        · exfalso
          have htake := congrArg (List.take α₁₀.length) hEq₀
          rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hlt)] at htake
          have hdrop := congrArg (List.drop α₁₀.length) hEq₀
          rw [List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hlt)] at hdrop
          rcases split_ofTerminals hdrop.symm with ⟨t, y', ht_eq, _, hy_eq⟩
          have ht_ne : t ≠ [] := by
            intro ht0; subst ht0
            have hlen := congrArg List.length ht_eq; simp [ofTerminals] at hlen; omega
          have hα2_eq : α₂₀ = α₁₀ ++ ofTerminals t := by
            have hd' := List.take_append_drop α₁₀.length α₂₀
            rw [← htake, ht_eq] at hd'; exact hd'.symm
          rcases dyckPrefix_tail_starts_open hα₁ hα₂ ht_ne hα2_eq with ⟨t', rfl⟩
          rw [hy_eq] at hfk
          rcases hfol₁ with rfl | ⟨w₁', rfl⟩ <;> simp [firstK] at hfk
        · have hαeq := List.append_inj_left hEq₀ heq_len
          exact ⟨congrArg liftSyms hαeq, rfl⟩
        · exfalso
          have htake := congrArg (List.take α₂₀.length) hEq₀.symm
          rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hgt)] at htake
          have hdrop := congrArg (List.drop α₂₀.length) hEq₀.symm
          rw [List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hgt)] at hdrop
          rcases split_ofTerminals hdrop.symm with ⟨t, w₂', ht_eq, _, hw2_eq⟩
          have ht_ne : t ≠ [] := by
            intro ht0; subst ht0
            have hlen := congrArg List.length ht_eq; simp [ofTerminals] at hlen; omega
          have hα1_eq : α₁₀ = α₂₀ ++ ofTerminals t := by
            have hd' := List.take_append_drop α₂₀.length α₁₀
            rw [← htake, ht_eq] at hd'; exact hd'.symm
          rcases dyckPrefix_tail_starts_open hα₂ hα₁ ht_ne hα1_eq with ⟨t', rfl⟩
          rcases hfol₂ with hw20 | ⟨w₂'', hw2_c⟩
          · rw [hw20] at hw2_eq; cases hw2_eq
          · rw [hw2_c] at hw2_eq; cases hw2_eq

/-- `dyck1Grammar` is NOT `LR(0)` (empty-string `ε` is a strict prefix of `"()"`). -/
theorem dyck1Grammar_not_isLR0 : ¬ IsLR0 dyck1Grammar := by
  intro hLR0
  have h0 : [] ∈ language dyck1Grammar :=
    RightmostDeriv.single ⟨[], ⟨(), []⟩, [], by simp [dyck1Grammar], rfl, rfl⟩
  have h1 : [] ++ [false, true] ∈ language dyck1Grammar := by
    have s1 : RightmostStep dyck1Grammar [.nt ()] [.tm false, .nt (), .tm true, .nt ()] :=
      ⟨[], ⟨(), [.tm false, .nt (), .tm true, .nt ()]⟩, [], by simp [dyck1Grammar], rfl, rfl⟩
    have s2 : RightmostStep dyck1Grammar [.tm false, .nt (), .tm true, .nt ()]
        [.tm false, .nt (), .tm true] :=
      ⟨[.tm false, .nt (), .tm true], ⟨(), []⟩, [], by simp [dyck1Grammar], rfl, rfl⟩
    have s3 : RightmostStep dyck1Grammar [.tm false, .nt (), .tm true] [.tm false, .tm true] :=
      ⟨[.tm false], ⟨(), []⟩, [true], by simp [dyck1Grammar], rfl, rfl⟩
    exact RightmostDeriv.snoc (RightmostDeriv.snoc (RightmostDeriv.single s1) s2) s3
  have hbad := lr0_prefix_free hLR0 h0 h1
  cases hbad

/-- Verified shift-reduce parse witness for `"()"` in `dyck1Grammar`: `runLR1Parser` accepts and
outputs the exact rightmost derivation rule sequence `[0, 1, 1]`. -/
theorem dyck1_parse_witness_parens :
    runLR1Parser dyck1Grammar [false, true] = some [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] := by
  let r0 : ProdRule Unit Bool := ⟨(), [.tm false, .nt (), .tm true, .nt ()]⟩
  let r1 : ProdRule Unit Bool := ⟨(), []⟩
  have hr0 : r0 ∈ dyck1Grammar.prods := by simp [dyck1Grammar, r0]
  have hr1 : r1 ∈ dyck1Grammar.prods := by simp [dyck1Grammar, r1]
  let st1 : RMStep Unit Bool := ⟨[], r0, []⟩
  let st2 : RMStep Unit Bool := ⟨[.tm false, .nt (), .tm true], r1, []⟩
  let st3 : RMStep Unit Bool := ⟨[.tm false], r1, [true]⟩
  have htr0 : ValidRMTrace dyck1Grammar [st1, st2, st3] [.nt ()] (ofTerminals [false, true]) :=
    ValidRMTrace.snoc st3 hr1 (ValidRMTrace.snoc st2 hr1 (ValidRMTrace.snoc st1 hr0 (.nil _)))
  have hw : [false, true] ∈ language dyck1Grammar := htr0.toDeriv
  have hcomp := knuth65_lr_parser_correct_and_linear dyck1Grammar 1 dyck1Grammar_isLR1
  have his := (hcomp.1 [false, true]).mpr hw
  rcases Option.isSome_iff_exists.mp his with ⟨tr, htr⟩
  rcases hcomp.2 [false, true] tr htr with ⟨steps', htr', hmap⟩
  have hseq := lrk_unambiguous dyck1Grammar_isLR1 htr' htr0
  subst hseq
  have htr_eq : tr = [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] := by
    clear htr hcomp his hw htr0 htr'
    have hlen := congrArg List.length hmap
    simp only [List.length_map, List.length_cons, List.length_nil] at hlen
    rcases tr with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | _⟩⟩⟩ <;> simp at hlen
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
    have h0 : i0 = ⟨0, by decide⟩ := by
      rcases i0 with ⟨v, hv⟩
      match v, hv, hmap.1 with
      | 0, _, _ => rfl
      | 1, _, hbad => simp [dyck1Grammar, st1, r0] at hbad
    have h1 : i1 = ⟨1, by decide⟩ := by
      rcases i1 with ⟨v, hv⟩
      match v, hv, hmap.2.1 with
      | 0, _, hbad => simp [dyck1Grammar, st2, r1] at hbad
      | 1, _, _ => rfl
    have h2 : i2 = ⟨1, by decide⟩ := by
      rcases i2 with ⟨v, hv⟩
      match v, hv, hmap.2.2 with
      | 0, _, hbad => simp [dyck1Grammar, st3, r1] at hbad
      | 1, _, _ => rfl
    subst h0 h1 h2; rfl
  rw [← htr_eq]; exact htr

/-- Left-recursive arithmetic expression grammar `E → E + T | T`, `T → a`
(`false` = `E`, `true` = `T`; `false` = `a`, `true` = `+`). -/
def arithGrammar : LRGrammar Bool Bool where
  start := false
  prods :=
    [⟨false, [.nt false, .tm true, .nt true]⟩,
     ⟨false, [.nt true]⟩,
     ⟨true, [.tm false]⟩]

/-- Exact 4-shape rightmost sentential-form invariant for `arithGrammar`. -/
private theorem arith_rm_invariant {γ : List (Sym Bool Bool)}
    (hd : RightmostDeriv arithGrammar [.nt false] γ) :
    (∃ w, (w = [] ∨ ∃ w', w = true :: w') ∧ γ = [.nt false] ++ ofTerminals w) ∨
    (∃ w, (w = [] ∨ ∃ w', w = true :: w') ∧ γ = [.nt false, .tm true, .nt true] ++ ofTerminals w) ∨
    (∃ w, (w = [] ∨ ∃ w', w = true :: w') ∧ γ = [.nt true] ++ ofTerminals w) ∨
    (∃ w, γ = ofTerminals w) := by
  induction hd with
  | refl => left; exact ⟨[], Or.inl rfl, rfl⟩
  | @snoc u v _ hstep ih =>
      rcases hstep with ⟨pre, pr, suf, hpm, heq, rfl⟩
      simp only [arithGrammar, List.mem_cons, List.not_mem_nil, or_false] at hpm
      rcases ih with ⟨w, hfol, hu⟩ | ⟨w, hfol, hu⟩ | ⟨w, hfol, hu⟩ | ⟨w, hu⟩
      · have h1 : [] ++ [.nt false] ++ ofTerminals w = pre ++ [.nt pr.lhs] ++ ofTerminals suf := by
          simpa [heq] using hu.symm
        rcases rightmost_nt_unique_local h1 with ⟨rfl, hnt, rfl⟩
        rcases hpm with rfl | rfl | rfl
        · right; left; exact ⟨w, hfol, by simp⟩
        · right; right; left; exact ⟨w, hfol, by simp⟩
        · simp at hnt
      · have h1 : [.nt false, .tm true] ++ [.nt true] ++ ofTerminals w =
            pre ++ [.nt pr.lhs] ++ ofTerminals suf := by
          simpa [heq, List.append_assoc] using hu.symm
        rcases rightmost_nt_unique_local h1 with ⟨rfl, hnt, rfl⟩
        rcases hpm with rfl | rfl | rfl
        · simp at hnt
        · simp at hnt
        · left; exact ⟨true :: false :: w, Or.inr ⟨false :: w, rfl⟩, by simp [ofTerminals]⟩
      · have h1 : [] ++ [.nt true] ++ ofTerminals w = pre ++ [.nt pr.lhs] ++ ofTerminals suf := by
          simpa [heq] using hu.symm
        rcases rightmost_nt_unique_local h1 with ⟨rfl, hnt, rfl⟩
        rcases hpm with rfl | rfl | rfl
        · simp at hnt
        · simp at hnt
        · right; right; right; exact ⟨false :: w, by simp [ofTerminals]⟩
      · exfalso; rw [hu] at heq; exact not_nt_mem_ofTerminals pr.lhs w (by rw [heq]; simp)

/-- `arithGrammar` (`E → E + T | T, T → a`) is `LR(1)`. -/
theorem arithGrammar_isLR1 : IsLR1 arithGrammar := by
  have hcls : ∀ {α₀ : List (Sym Bool Bool)} {p₀ : ProdRule Bool Bool} {w : List Bool},
      p₀ ∈ arithGrammar.prods →
      RightmostDeriv arithGrammar [.nt false] (α₀ ++ [.nt p₀.lhs] ++ ofTerminals w) →
      (w = [] ∨ ∃ w', w = true :: w') ∧
      ((α₀ = [] ∧ p₀ = ⟨false, [.nt false, .tm true, .nt true]⟩) ∨
       (α₀ = [] ∧ p₀ = ⟨false, [.nt true]⟩) ∨
       (α₀ = [] ∧ p₀ = ⟨true, [.tm false]⟩) ∨
       (α₀ = [.nt false, .tm true] ∧ p₀ = ⟨true, [.tm false]⟩)) := by
    intro α₀ p₀ w hpm hd
    simp only [arithGrammar, List.mem_cons, List.not_mem_nil, or_false] at hpm
    rcases arith_rm_invariant hd with ⟨w', hfol, hγ⟩ | ⟨w', hfol, hγ⟩ | ⟨w', hfol, hγ⟩ | ⟨w', hγ⟩
    · have h1 : α₀ ++ [.nt p₀.lhs] ++ ofTerminals w = [] ++ [.nt false] ++ ofTerminals w' := by
        simpa using hγ
      rcases rightmost_nt_unique_local h1 with ⟨rfl, hlhs, rfl⟩
      rcases hpm with rfl | rfl | rfl
      · exact ⟨hfol, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨hfol, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      · simp at hlhs
    · have h1 : α₀ ++ [.nt p₀.lhs] ++ ofTerminals w =
          [.nt false, .tm true] ++ [.nt true] ++ ofTerminals w' := by simpa [List.append_assoc] using hγ
      rcases rightmost_nt_unique_local h1 with ⟨rfl, hlhs, rfl⟩
      rcases hpm with rfl | rfl | rfl
      · simp at hlhs
      · simp at hlhs
      · exact ⟨hfol, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    · have h1 : α₀ ++ [.nt p₀.lhs] ++ ofTerminals w = [] ++ [.nt true] ++ ofTerminals w' := by
        simpa using hγ
      rcases rightmost_nt_unique_local h1 with ⟨rfl, hlhs, rfl⟩
      rcases hpm with rfl | rfl | rfl
      · simp at hlhs
      · simp at hlhs
      · exact ⟨hfol, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    · exact False.elim (not_nt_mem_ofTerminals p₀.lhs w' (by rw [← hγ]; simp))
  intro α₁ α₂ p₁ p₂ w₁ w₂ y h₁ h₂ hEq hfk
  rcases augment_handle_cases arithGrammar h₁ with ⟨rfl, rfl, rfl⟩ | ⟨α₁₀, p₁₀, rfl, rfl, hp₁₀, hd₁₀⟩
  · have hy0 : y = [] := by cases y with | nil => rfl | cons _ _ => simp [firstK] at hfk
    subst hy0
    rcases augment_handle_cases arithGrammar h₂ with ⟨rfl, rfl, rfl⟩ | ⟨α₂₀, p₂₀, rfl, rfl, hp₂₀, hd₂₀⟩
    · exact ⟨rfl, rfl⟩
    · exfalso
      rcases hcls hp₂₀ hd₂₀ with ⟨_, hc₂⟩
      have hEq₀ : [.nt false] = α₂₀ ++ p₂₀.rhs ++ ofTerminals w₂ := by
        apply liftSyms_injective
        simpa [arithGrammar, liftSyms, liftProd, liftSym, List.map_append,
          ← liftSyms_ofTerminals (N := Bool)] using hEq
      rcases hc₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hEq₀
  · rcases hcls hp₁₀ hd₁₀ with ⟨_, hc₁⟩
    rcases augment_handle_cases arithGrammar h₂ with ⟨rfl, rfl, rfl⟩ | ⟨α₂₀, p₂₀, rfl, rfl, hp₂₀, hd₂₀⟩
    · exfalso
      have hEq₀ : α₁₀ ++ p₁₀.rhs ++ ofTerminals y = [.nt false] := by
        apply liftSyms_injective
        simpa [arithGrammar, liftSyms, liftProd, liftSym, List.map_append,
          ← liftSyms_ofTerminals (N := Bool)] using hEq
      rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hEq₀
    · rcases hcls hp₂₀ hd₂₀ with ⟨_, hc₂⟩
      have hEq₀ : α₁₀ ++ p₁₀.rhs ++ ofTerminals y = α₂₀ ++ p₂₀.rhs ++ ofTerminals w₂ := by
        apply liftSyms_injective
        simpa [liftSyms, liftProd, liftSym, List.map_append, ← liftSyms_ofTerminals (N := Bool)] using hEq
      rcases hc₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hc₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals try exact ⟨rfl, rfl⟩
      all_goals simp at hEq₀

/-- `arithGrammar` is NOT `LR(0)` (`"a"` is a strict prefix of `"a + a"`). -/
theorem arithGrammar_not_isLR0 : ¬ IsLR0 arithGrammar := by
  intro hLR0
  have ha : [false] ∈ language arithGrammar := by
    have s1 : RightmostStep arithGrammar [.nt false] [.nt true] :=
      ⟨[], ⟨false, [.nt true]⟩, [], by simp [arithGrammar], rfl, rfl⟩
    have s2 : RightmostStep arithGrammar [.nt true] [.tm false] :=
      ⟨[], ⟨true, [.tm false]⟩, [], by simp [arithGrammar], rfl, rfl⟩
    exact RightmostDeriv.snoc (RightmostDeriv.single s1) s2
  have haa : [false] ++ [true, false] ∈ language arithGrammar := by
    have s1 : RightmostStep arithGrammar [.nt false] [.nt false, .tm true, .nt true] :=
      ⟨[], ⟨false, [.nt false, .tm true, .nt true]⟩, [], by simp [arithGrammar], rfl, rfl⟩
    have s2 : RightmostStep arithGrammar [.nt false, .tm true, .nt true]
        [.nt false, .tm true, .tm false] :=
      ⟨[.nt false, .tm true], ⟨true, [.tm false]⟩, [], by simp [arithGrammar], rfl, rfl⟩
    have s3 : RightmostStep arithGrammar [.nt false, .tm true, .tm false]
        [.nt true, .tm true, .tm false] :=
      ⟨[], ⟨false, [.nt true]⟩, [true, false], by simp [arithGrammar], rfl, rfl⟩
    have s4 : RightmostStep arithGrammar [.nt true, .tm true, .tm false]
        [.tm false, .tm true, .tm false] :=
      ⟨[], ⟨true, [.tm false]⟩, [true, false], by simp [arithGrammar], rfl, rfl⟩
    exact RightmostDeriv.snoc (RightmostDeriv.snoc (RightmostDeriv.snoc
      (RightmostDeriv.single s1) s2) s3) s4
  have hbad := lr0_prefix_free hLR0 ha haa
  cases hbad

/-- Verified shift-reduce parse witness for `"a + a"` in `arithGrammar`: `runLR1Parser` accepts
and outputs the exact rightmost derivation rule sequence `[0, 2, 1, 2]`. -/
theorem arith_parse_witness_add :
    runLR1Parser arithGrammar [false, true, false] =
      some [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by
  let r0 : ProdRule Bool Bool := ⟨false, [.nt false, .tm true, .nt true]⟩
  let r1 : ProdRule Bool Bool := ⟨false, [.nt true]⟩
  let r2 : ProdRule Bool Bool := ⟨true, [.tm false]⟩
  have hr0 : r0 ∈ arithGrammar.prods := by simp [arithGrammar, r0]
  have hr1 : r1 ∈ arithGrammar.prods := by simp [arithGrammar, r1]
  have hr2 : r2 ∈ arithGrammar.prods := by simp [arithGrammar, r2]
  let st1 : RMStep Bool Bool := ⟨[], r0, []⟩
  let st2 : RMStep Bool Bool := ⟨[.nt false, .tm true], r2, []⟩
  let st3 : RMStep Bool Bool := ⟨[], r1, [true, false]⟩
  let st4 : RMStep Bool Bool := ⟨[], r2, [true, false]⟩
  have htr0 : ValidRMTrace arithGrammar [st1, st2, st3, st4] [.nt false]
      (ofTerminals [false, true, false]) :=
    ValidRMTrace.snoc st4 hr2 (ValidRMTrace.snoc st3 hr1
      (ValidRMTrace.snoc st2 hr2 (ValidRMTrace.snoc st1 hr0 (.nil _))))
  have hw : [false, true, false] ∈ language arithGrammar := htr0.toDeriv
  have hcomp := knuth65_lr_parser_correct_and_linear arithGrammar 1 arithGrammar_isLR1
  have his := (hcomp.1 [false, true, false]).mpr hw
  rcases Option.isSome_iff_exists.mp his with ⟨tr, htr⟩
  rcases hcomp.2 [false, true, false] tr htr with ⟨steps', htr', hmap⟩
  have hseq := lrk_unambiguous arithGrammar_isLR1 htr' htr0
  subst hseq
  have htr_eq : tr = [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] := by
    clear htr hcomp his hw htr0 htr'
    have hlen := congrArg List.length hmap
    simp only [List.length_map, List.length_cons, List.length_nil] at hlen
    rcases tr with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | ⟨i3, _ | _⟩⟩⟩⟩ <;> simp at hlen
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
    have h0 : i0 = ⟨0, by decide⟩ := by
      rcases i0 with ⟨v, hv⟩
      match v, hv, hmap.1 with
      | 0, _, _ => rfl
      | 1, _, hbad => simp [arithGrammar, st1, r0] at hbad
      | 2, _, hbad => simp [arithGrammar, st1, r0] at hbad
    have h1 : i1 = ⟨2, by decide⟩ := by
      rcases i1 with ⟨v, hv⟩
      match v, hv, hmap.2.1 with
      | 0, _, hbad => simp [arithGrammar, st2, r2] at hbad
      | 1, _, hbad => simp [arithGrammar, st2, r2] at hbad
      | 2, _, _ => rfl
    have h2 : i2 = ⟨1, by decide⟩ := by
      rcases i2 with ⟨v, hv⟩
      match v, hv, hmap.2.2.1 with
      | 0, _, hbad => simp [arithGrammar, st3, r1] at hbad
      | 1, _, _ => rfl
      | 2, _, hbad => simp [arithGrammar, st3, r1] at hbad
    have h3 : i3 = ⟨2, by decide⟩ := by
      rcases i3 with ⟨v, hv⟩
      match v, hv, hmap.2.2.2 with
      | 0, _, hbad => simp [arithGrammar, st4, r2] at hbad
      | 1, _, hbad => simp [arithGrammar, st4, r2] at hbad
      | 2, _, _ => rfl
    subst h0 h1 h2 h3; rfl
  rw [← htr_eq]; exact htr

/-- **Flagship Theorem 3 (`knuth65_hierarchy_sharpness_and_witnesses`):**
Collects the strict hierarchy separations, non-closure witness, ambiguity barrier, and
kernel-verified `LR(1)` shift-reduce parse traces:
1. `LR(0) ⊊ LR(1)` via `prefixGrammar` (`{[()], [(), ()]}` is `LR(1)` but not `LR(0)`).
2. `LR(0)` languages are NOT closed under finite union (`singleAGrammar` and `doubleAGrammar`
   are both `LR(0)`, yet their union `language prefixGrammar` is not `LR(0)`).
3. Ambiguity barrier: `ambigExprGrammar` (`S → S + S | a`) is not `LR(k)` for any `k : ℕ`.
4. `dyck1Grammar` (`S → ( S ) S | ε`) is `LR(1)` and not `LR(0)`, with verified shift-reduce
   parse trace `[0, 1, 1]` on `"()"`.
5. `arithGrammar` (`E → E + T | T, T → a`) is `LR(1)` and not `LR(0)`, with verified shift-reduce
   parse trace `[0, 2, 1, 2]` on `"a + a"`. -/
theorem knuth65_hierarchy_sharpness_and_witnesses :
    (IsLR1Language (language prefixGrammar) ∧ ¬ IsLR0Language (language prefixGrammar)) ∧
    (IsLR0Language (language singleAGrammar) ∧ IsLR0Language (language doubleAGrammar) ∧
      ¬ IsLR0Language (language singleAGrammar ∪ language doubleAGrammar)) ∧
    (∀ k : ℕ, ¬ IsLRk ambigExprGrammar k) ∧
    (IsLR1 dyck1Grammar ∧ ¬ IsLR0 dyck1Grammar ∧
      runLR1Parser dyck1Grammar [false, true] =
        some [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩]) ∧
    (IsLR1 arithGrammar ∧ ¬ IsLR0 arithGrammar ∧
      runLR1Parser arithGrammar [false, true, false] =
        some [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) :=
  ⟨⟨⟨Unit, inferInstance, prefixGrammar, prefixGrammar_isLR1, rfl⟩, not_isLR0Language_prefix⟩,
   ⟨⟨Unit, inferInstance, singleAGrammar, singleAGrammar_isLR0, rfl⟩,
    ⟨Unit, inferInstance, doubleAGrammar, doubleAGrammar_isLR0, rfl⟩,
    by rw [← language_prefixGrammar]; exact not_isLR0Language_prefix⟩,
   ambigExprGrammar_not_lrk,
   ⟨dyck1Grammar_isLR1, dyck1Grammar_not_isLR0, dyck1_parse_witness_parens⟩,
   ⟨arithGrammar_isLR1, arithGrammar_not_isLR0, arith_parse_witness_add⟩⟩

end SharpnessWitnesses

end PNP.Knuth65LRkDPDAEquivalenceTheorem
