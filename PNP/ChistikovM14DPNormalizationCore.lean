/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ChistikovM14UnaryPDASLPCore

/-!
# Chistikov and Majumdar (2014) Module 2a: Lemma 3 and DP Normalization Invariants

This module establishes the transcript-to-indicator-pair compiler (`Lemma 3`) and the invariant
and potential-function framework supporting the UDPDA-to-transcript dynamic programming algorithm
(`Lemma 4`) in Dmitry Chistikov and Rupak Majumdar, *"Unary Pushdown Automata and Straight-Line
Programs"* (*ICALP 2014*, Part II, LNCS 8573, pp. 146-157, `doi:10.1007/978-3-662-43951-7_13`;
full proof version `arXiv:1403.0509v1`, 2014).

## Main Components

1. **Transcript-to-Indicator-Pair Compilation (`Lemma 3`, `lemma3_trans_to_char`):**
   - Implements the substitution `h1 : af |-> 1`, `h2 : a |-> 0`, `h3 : f |-> eps` over `OptVar`
     with non-empty CNF rules (`MixSym` bottom-up `(whole, noFirst, noLast, noBoth)` pass followed
     by `mixToBool`), incorporating explicit repairs for sentinel `a` prefixing, junction trailing
     `a^{-1}` deletion, and epsilon-loop `f`-membership guarding.
2. **DP Normalization State and Potential (`Section 4.2` Setup):**
   - Defines `normTranscript`, `upTranscript_accepts_iff`, `StackOpaqueRun`, `EdgeRun`,
     `NonRetTrans`, shared `dpInitSLP` (`stateTokVar`), `DPStatus`, potential `dpPhi`, and
     initial state `dpInitState`.
-/

set_option autoImplicit false

namespace PNP.ChistikovM14DPNormalizationCore

open PNP.GJL21BalancedSLPAndBLRSSW15HeavyPathCore
open PNP.ChistikovM14UnaryPDASLPCore
open PNP.RS59FiniteAutomataCore
open PNP.CS63DyckAndCFGCore

/-! ## Section 1: Transcript-to-Indicator-Pair Compilation (`Lemma 3`) -/

/-- Intermediate alphabet `{a, f, 0, 1}` used during `h1 : af |-> 1` compression before dropping
remaining `f` symbols and mapping `a` to `0`. -/
inductive MixSym where
  | a
  | f
  | b0
  | b1
  deriving DecidableEq, Repr

/-- Number of input-reading `a` letters occurring in a transcript list `w`. -/
def countA : List HistSym → Nat
  | [] => 0
  | .a :: xs => 1 + countA xs
  | .f :: xs => countA xs

/-- Additivity of `countA` over list concatenation. -/
theorem countA_append (xs ys : List HistSym) :
    countA (xs ++ ys) = countA xs + countA ys := by
  induction xs with
  | nil => simp [countA]
  | cons x xs ih =>
    cases x <;> simp only [List.cons_append, countA, ih]
    omega

/-- Repeats a list `xs` `m` times (`repeatList xs (m + 1) = repeatList xs m ++ xs`). -/
def repeatList {α : Type} (xs : List α) : Nat → List α
  | 0 => []
  | m + 1 => repeatList xs m ++ xs

/-- Additivity of `repeatList` over repetition counts. -/
theorem repeatList_add {α : Type} (xs : List α) (m1 m2 : Nat) :
    repeatList xs (m1 + m2) = repeatList xs m1 ++ repeatList xs m2 := by
  induction m2 with
  | zero => simp [repeatList]
  | succ k ih =>
    rw [← Nat.add_assoc, repeatList, repeatList, ih, List.append_assoc]

/-- `countA` multiplies under `repeatList`. -/
theorem countA_repeatList (xs : List HistSym) (m : Nat) :
    countA (repeatList xs m) = m * countA xs := by
  induction m with
  | zero => simp [repeatList, countA]
  | succ k ih =>
    rw [repeatList, countA_append, ih, Nat.succ_mul]

/-- Length multiplies under `repeatList`. -/
theorem length_repeatList {α : Type} (xs : List α) (m : Nat) :
    (repeatList xs m).length = m * xs.length := by
  induction m with
  | zero => simp [repeatList]
  | succ k ih =>
    rw [repeatList, List.length_append, ih, Nat.succ_mul]

/-- Propositional witness that transcript `w` contains an accepting marker `.f` preceded by
exactly `n` occurrences of `.a`. -/
def HasFAtCount (w : List HistSym) (n : Nat) : Prop :=
  Exists (fun u : List HistSym => Exists (fun v : List HistSym =>
    w = u ++ [.f] ++ v /\ countA u = n))

/-- Monotonicity of `HasFAtCount` when appending symbols on the right. -/
theorem HasFAtCount.append_right {w₁ : List HistSym} (w₂ : List HistSym) {n : Nat}
    (h : HasFAtCount w₁ n) : HasFAtCount (w₁ ++ w₂) n := by
  rcases h with ⟨u, v, rfl, hc⟩
  exact ⟨u, v ++ w₂, by simp [List.append_assoc], hc⟩

/-- Characterization of `HasFAtCount` on `w₁ ++ w₂`. -/
theorem hasFAtCount_append_iff (w₁ w₂ : List HistSym) (n : Nat) :
    HasFAtCount (w₁ ++ w₂) n <->
      HasFAtCount w₁ n \/ (countA w₁ <= n /\ HasFAtCount w₂ (n - countA w₁)) := by
  constructor
  · rintro ⟨u, v, heq, hc⟩
    induction w₁ generalizing n u with
    | nil =>
      right
      exact ⟨Nat.zero_le n, u, v, heq, by simp [countA, hc]⟩
    | cons x xs ih =>
      cases u with
      | nil =>
        simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        left
        exact ⟨[], xs, rfl, hc⟩
      | cons y u' =>
        simp only [List.cons_append, List.cons.injEq] at heq
        obtain ⟨rfl, hrest⟩ := heq
        cases x with
        | a =>
          simp only [countA] at hc
          have hsub : n = 1 + countA u' := hc.symm
          have hrec := ih (countA u') u' hrest rfl
          rcases hrec with ⟨u1, v1, hx, hcu1⟩ | ⟨hle, u2, v2, hy, hcu2⟩
          · left
            exact ⟨.a :: u1, v1, by rw [hx]; rfl, by simp [countA, hcu1, hsub]⟩
          · right
            refine ⟨by simp [countA]; omega, u2, v2, hy, ?_⟩
            simp only [countA]
            rw [hcu2]
            omega
        | f =>
          simp only [countA] at hc
          have hrec := ih n u' hrest hc
          rcases hrec with ⟨u1, v1, hx, hcu1⟩ | ⟨hle, u2, v2, hy, hcu2⟩
          · left
            exact ⟨.f :: u1, v1, by rw [hx]; rfl, hcu1⟩
          · right
            exact ⟨hle, u2, v2, hy, hcu2⟩
  · rintro (h | ⟨hle, u, v, rfl, hc⟩)
    · exact h.append_right w₂
    · refine ⟨w₁ ++ u, v, by simp [List.append_assoc], ?_⟩
      rw [countA_append, hc]
      omega

/-- Exact `h1 : af |-> 1` rewriting on `List HistSym`. -/
def applyH1 : List HistSym → List MixSym
  | [] => []
  | [.a] => [.a]
  | .a :: .f :: rest => .b1 :: applyH1 rest
  | .a :: .a :: rest => .a :: applyH1 (.a :: rest)
  | .f :: rest => .f :: applyH1 rest

private theorem applyH1_cons_af (rest : List HistSym) :
    applyH1 (.a :: .f :: rest) = .b1 :: applyH1 rest := rfl

private theorem applyH1_cons_aa (rest : List HistSym) :
    applyH1 (.a :: .a :: rest) = .a :: applyH1 (.a :: rest) := rfl

private theorem applyH1_cons_f (rest : List HistSym) :
    applyH1 (.f :: rest) = .f :: applyH1 rest := rfl

/-- Mapping from `MixSym` to `List Bool` realizing `h2 : a |-> 0` and `h3 : f |-> eps`. -/
def mixSymToBool : MixSym → List Bool
  | .a => [false]
  | .b0 => [false]
  | .b1 => [true]
  | .f => []

/-- Composed homomorphism `h3 o h2` on `List MixSym`. -/
def evalMix : List MixSym → List Bool
  | [] => []
  | x :: xs => mixSymToBool x ++ evalMix xs

/-- Combined transcript compression `h3 o h2 o h1` on finite words over `{a, f}`. -/
def compressHist (w : List HistSym) : List Bool :=
  evalMix (applyH1 w)

/-- Additivity of `evalMix` over list concatenation. -/
theorem evalMix_append (xs ys : List MixSym) :
    evalMix (xs ++ ys) = evalMix xs ++ evalMix ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, evalMix, ih, List.append_assoc]

/-- Non-emptiness of `applyH1 w` whenever `w` is non-empty. -/
theorem applyH1_ne_nil : forall {w : List HistSym}, Ne w [] → Ne (applyH1 w) []
  | [], h => False.elim (h rfl)
  | [.a], _ => by simp [applyH1]
  | .a :: .f :: _, _ => by simp [applyH1]
  | .a :: .a :: _, _ => by simp [applyH1]
  | .f :: _, _ => by simp [applyH1]

/-- Head-`.f` characterization for `applyH1`: `applyH1 w` starts with `.f` iff `w` starts with `.f`. -/
theorem applyH1_head?_f_iff : forall w : List HistSym,
    (applyH1 w).head? = some .f <-> w.head? = some .f
  | [] => by simp [applyH1]
  | [.a] => by simp [applyH1]
  | .a :: .f :: _ => by simp [applyH1]
  | .a :: .a :: _ => by simp [applyH1]
  | .f :: _ => by simp [applyH1]

-- Helper: `getLast?` of `x :: xs` equals `getLast? xs` when `xs ≠ []`.
private theorem getLast?_cons_ne {α : Type} (x : α) {xs : List α} (hne : Ne xs []) :
    (x :: xs).getLast? = xs.getLast? := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => exact List.getLast?_cons

/-- Last-`.a` characterization for `applyH1`: `applyH1 w` ends with `.a` iff `w` ends with `.a`. -/
theorem applyH1_getLast?_a_iff : forall w : List HistSym,
    (applyH1 w).getLast? = some .a <-> w.getLast? = some .a
  | [] => by simp [applyH1]
  | [.a] => by simp [applyH1]
  | .a :: .f :: rest => by
    cases rest with
    | nil => simp [applyH1]
    | cons x xs =>
      have hne1 : Ne (applyH1 (x :: xs)) [] := applyH1_ne_nil (List.cons_ne_nil x xs)
      have hne2 : Ne (x :: xs) [] := List.cons_ne_nil x xs
      rw [applyH1_cons_af, getLast?_cons_ne MixSym.b1 hne1,
        getLast?_cons_ne HistSym.a (List.cons_ne_nil HistSym.f (x :: xs)),
        getLast?_cons_ne HistSym.f hne2]
      exact applyH1_getLast?_a_iff (x :: xs)
  | .a :: .a :: rest => by
    have hne1 : Ne (applyH1 (.a :: rest)) [] := applyH1_ne_nil (List.cons_ne_nil HistSym.a rest)
    rw [applyH1_cons_aa, getLast?_cons_ne MixSym.a hne1,
      getLast?_cons_ne HistSym.a (List.cons_ne_nil HistSym.a rest)]
    exact applyH1_getLast?_a_iff (.a :: rest)
  | .f :: rest => by
    cases rest with
    | nil => simp [applyH1]
    | cons x xs =>
      have hne1 : Ne (applyH1 (x :: xs)) [] := applyH1_ne_nil (List.cons_ne_nil x xs)
      rw [applyH1_cons_f, getLast?_cons_ne MixSym.f hne1, getLast?_cons_ne HistSym.f (List.cons_ne_nil x xs)]
      exact applyH1_getLast?_a_iff (x :: xs)

-- Helper: `(x :: xs).dropLast = x :: xs.dropLast` when `xs ≠ []`.
private theorem dropLast_cons_ne {α : Type} (x : α) {xs : List α} (hne : Ne xs []) :
    (x :: xs).dropLast = x :: xs.dropLast := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

/-- Boundary-merging law for `applyH1`: when `w1` ends with `.a` and `w2` starts with `.f`,
`applyH1 (w1 ++ w2)` merges their boundary into `.b1`. -/
theorem applyH1_append_merge : forall (w1 w2 : List HistSym),
    w1.getLast? = some .a → w2.head? = some .f →
    applyH1 (w1 ++ w2) = (applyH1 w1).dropLast ++ [.b1] ++ (applyH1 w2).tail
  | [], _, h1, _ => by simp at h1
  | [.a], [], _, h2 => by simp at h2
  | [.a], .f :: v, _, _ => by simp [applyH1]
  | [.a], .a :: _, _, h2 => by simp at h2
  | .a :: .f :: rest, w2, h1, h2 => by
    cases rest with
    | nil => simp at h1
    | cons x xs =>
      have hne : Ne (x :: xs) [] := List.cons_ne_nil x xs
      have hne1 : Ne (applyH1 (x :: xs)) [] := applyH1_ne_nil hne
      have h1' : (x :: xs).getLast? = some .a := by
        simpa [getLast?_cons_ne HistSym.f hne,
          getLast?_cons_ne HistSym.a (List.cons_ne_nil HistSym.f (x :: xs))] using h1
      have ih := applyH1_append_merge (x :: xs) w2 h1' h2
      change applyH1 (.a :: .f :: (x :: xs ++ w2)) = _
      rw [applyH1_cons_af, applyH1_cons_af, ih, dropLast_cons_ne MixSym.b1 hne1]
      simp [List.append_assoc]
  | .a :: .a :: rest, w2, h1, h2 => by
    have hne : Ne (.a :: rest) [] := List.cons_ne_nil HistSym.a rest
    have hne1 : Ne (applyH1 (.a :: rest)) [] := applyH1_ne_nil hne
    have h1' : (.a :: rest).getLast? = some .a := by
      simpa [getLast?_cons_ne HistSym.a hne] using h1
    have ih := applyH1_append_merge (.a :: rest) w2 h1' h2
    change applyH1 (.a :: .a :: (rest ++ w2)) = _
    rw [applyH1_cons_aa, applyH1_cons_aa]
    change MixSym.a :: applyH1 ((.a :: rest) ++ w2) = _
    rw [ih, dropLast_cons_ne MixSym.a hne1]
    simp [List.append_assoc]
  | .f :: rest, w2, h1, h2 => by
    cases rest with
    | nil => simp at h1
    | cons x xs =>
      have hne : Ne (x :: xs) [] := List.cons_ne_nil x xs
      have hne1 : Ne (applyH1 (x :: xs)) [] := applyH1_ne_nil hne
      have h1' : (x :: xs).getLast? = some .a := by
        simpa [getLast?_cons_ne HistSym.f hne] using h1
      have ih := applyH1_append_merge (x :: xs) w2 h1' h2
      change applyH1 (.f :: (x :: xs ++ w2)) = _
      rw [applyH1_cons_f, applyH1_cons_f, ih, dropLast_cons_ne MixSym.f hne1]
      simp [List.append_assoc]

/-- Non-merging concatenation law for `applyH1`: when `w1` does not end with `.a` or `w2` does
not start with `.f`, `applyH1` distributes over `w1 ++ w2`. -/
theorem applyH1_append_no_merge : forall (w1 w2 : List HistSym),
    Not (w1.getLast? = some .a /\ w2.head? = some .f) →
    applyH1 (w1 ++ w2) = applyH1 w1 ++ applyH1 w2
  | [], w2, _ => by simp [applyH1]
  | [.a], [], _ => by simp [applyH1]
  | [.a], .a :: v, _ => by simp [applyH1]
  | [.a], .f :: v, h => False.elim (h ⟨rfl, rfl⟩)
  | .a :: .f :: rest, w2, h => by
    cases rest with
    | nil => simp [applyH1]
    | cons x xs =>
      have hne : Ne (x :: xs) [] := List.cons_ne_nil x xs
      have h' : Not ((x :: xs).getLast? = some .a /\ w2.head? = some .f) := by
        rintro ⟨ha, hf⟩
        exact h ⟨by simpa [getLast?_cons_ne HistSym.f hne,
          getLast?_cons_ne HistSym.a (List.cons_ne_nil HistSym.f (x :: xs))] using ha, hf⟩
      change applyH1 (.a :: .f :: (x :: xs ++ w2)) = _
      rw [applyH1_cons_af, applyH1_cons_af, applyH1_append_no_merge (x :: xs) w2 h']
      rfl
  | .a :: .a :: rest, w2, h => by
    have hne : Ne (.a :: rest) [] := List.cons_ne_nil HistSym.a rest
    have h' : Not ((.a :: rest).getLast? = some .a /\ w2.head? = some .f) := by
      rintro ⟨ha, hf⟩
      exact h ⟨by simpa [getLast?_cons_ne HistSym.a hne] using ha, hf⟩
    change applyH1 (.a :: .a :: (rest ++ w2)) = _
    rw [applyH1_cons_aa, applyH1_cons_aa]
    change MixSym.a :: applyH1 ((.a :: rest) ++ w2) = _
    rw [applyH1_append_no_merge (.a :: rest) w2 h']
    rfl
  | .f :: rest, w2, h => by
    cases rest with
    | nil => simp [applyH1]
    | cons x xs =>
      have hne : Ne (x :: xs) [] := List.cons_ne_nil x xs
      have h' : Not ((x :: xs).getLast? = some .a /\ w2.head? = some .f) := by
        rintro ⟨ha, hf⟩
        exact h ⟨by simpa [getLast?_cons_ne HistSym.f hne] using ha, hf⟩
      change applyH1 (.f :: (x :: xs ++ w2)) = _
      rw [applyH1_cons_f, applyH1_cons_f, applyH1_append_no_merge (x :: xs) w2 h']
      rfl

/-- Dropping leading `.f` markers from a transcript word. -/
def dropLeadingF : List HistSym → List HistSym
  | .f :: xs => dropLeadingF xs
  | xs => xs

/-- `dropLeadingF` preserves `countA`. -/
theorem countA_dropLeadingF (w : List HistSym) : countA (dropLeadingF w) = countA w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | a => rfl
    | f => simp only [dropLeadingF, countA, ih]

/-- `dropLeadingF` preserves `compressHist`. -/
theorem compressHist_dropLeadingF (w : List HistSym) :
    compressHist (dropLeadingF w) = compressHist w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | a => rfl
    | f =>
      simp only [dropLeadingF, compressHist, applyH1_cons_f, evalMix, mixSymToBool,
        List.nil_append] at ih ⊢
      exact ih

/-- `dropLeadingF` preserves `HasFAtCount` at positive counts `n + 1`. -/
theorem hasFAtCount_dropLeadingF_succ (w : List HistSym) (n : Nat) :
    HasFAtCount (dropLeadingF w) (n + 1) <-> HasFAtCount w (n + 1) := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | a => rfl
    | f =>
      simp only [dropLeadingF]
      rw [ih]
      constructor
      · intro h
        rcases h with ⟨u, v, rfl, hc⟩
        exact ⟨.f :: u, v, rfl, hc⟩
      · rintro ⟨u, v, heq, hc⟩
        cases u with
        | nil => simp [countA] at hc
        | cons y u' =>
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨rfl, hrest⟩ := heq
          exact ⟨u', v, hrest, hc⟩

-- Length bound for `dropLeadingF`.
private theorem length_dropLeadingF_le (w : List HistSym) : (dropLeadingF w).length <= w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | a => exact Nat.le_refl _
    | f => exact Nat.le_trans ih (Nat.le_succ _)

/-- `dropLeadingF w` is either empty or starts with `.a`. -/
theorem dropLeadingF_cases (w : List HistSym) :
    dropLeadingF w = [] \/ Exists (fun w' : List HistSym => dropLeadingF w = .a :: w') := by
  induction w with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    cases x with
    | a => exact Or.inr ⟨xs, rfl⟩
    | f => exact ih

/-- `compressHist` on `.a :: w` always has exact length `countA w + 1`. -/
theorem compressHist_cons_a_length (w : List HistSym) :
    (compressHist (.a :: w)).length = countA w + 1 := by
  induction hw : w.length using Nat.strong_induction_on generalizing w with
  | h len ih =>
    cases w with
    | nil => simp [compressHist, applyH1, evalMix, mixSymToBool, countA]
    | cons x xs =>
      cases x with
      | a =>
        have hrec := ih xs.length (by simp [← hw]) xs rfl
        have heq : compressHist (.a :: .a :: xs) = false :: compressHist (.a :: xs) := by
          simp [compressHist, applyH1_cons_aa, evalMix, mixSymToBool]
        rw [heq, List.length_cons, hrec]
        simp [countA]
        omega
      | f =>
        have heq : compressHist (.a :: .f :: xs) = true :: compressHist (dropLeadingF xs) := by
          simp only [compressHist, applyH1_cons_af, evalMix, mixSymToBool, List.singleton_append]
          exact congrArg (true :: ·) (compressHist_dropLeadingF xs).symm
        rw [heq, List.length_cons]
        rcases dropLeadingF_cases xs with hnil | ⟨w', hcons⟩
        · rw [hnil]
          have hcnt : countA (.f :: xs) = 0 := by
            simp only [countA, ← countA_dropLeadingF xs, hnil]
          rw [hcnt]
          rfl
        · rw [hcons]
          have hlt : w'.length < len := by
            have hle : (dropLeadingF xs).length <= xs.length := length_dropLeadingF_le xs
            rw [hcons, List.length_cons] at hle
            rw [← hw, List.length_cons]
            omega
          have hrec := ih w'.length hlt w' rfl
          have hcnt : countA (.f :: xs) = 1 + countA w' := by
            simp only [countA, ← countA_dropLeadingF xs, hcons]
          rw [hrec, hcnt]
          omega

/-- Exact correspondence between `(compressHist (.a :: w))[n]!` and `HasFAtCount w n` for
all `n <= countA w`. -/
theorem compressHist_cons_a_getElem!_iff (w : List HistSym) (n : Nat) (hn : n <= countA w) :
    (compressHist (.a :: w))[n]! = true <-> HasFAtCount w n := by
  induction hw : w.length using Nat.strong_induction_on generalizing w n hn with
  | h len ih =>
    cases w with
    | nil =>
      simp only [countA] at hn
      have hn0 : n = 0 := by omega
      subst hn0
      simp only [compressHist, applyH1, evalMix, mixSymToBool, List.append_nil, List.getElem!_cons_zero]
      constructor
      · intro h; cases h
      · rintro ⟨u, v, heq, _⟩
        cases u <;> simp at heq
    | cons x xs =>
      cases x with
      | a =>
        have heq : compressHist (.a :: .a :: xs) = false :: compressHist (.a :: xs) := by
          simp [compressHist, applyH1_cons_aa, evalMix, mixSymToBool]
        rw [heq]
        cases n with
        | zero =>
          simp only [List.getElem!_cons_zero]
          constructor
          · intro h; cases h
          · rintro ⟨u, v, hsplit, hc⟩
            cases u with
            | nil => simp at hsplit
            | cons y u' =>
              simp only [List.cons_append, List.cons.injEq] at hsplit
              rw [← hsplit.1] at hc
              simp [countA] at hc
        | succ m =>
          have hm : m <= countA xs := by simp only [countA] at hn; omega
          have hlt : xs.length < len := by rw [← hw, List.length_cons]; omega
          have hrec := ih xs.length hlt xs m hm rfl
          simp only [List.getElem!_cons_succ]
          rw [hrec]
          constructor
          · rintro ⟨u, v, hxs, hc⟩
            exact ⟨.a :: u, v, by rw [hxs]; rfl, by simp [countA, hc, Nat.add_comm]⟩
          · rintro ⟨u, v, hsplit, hc⟩
            cases u with
            | nil => simp at hsplit
            | cons y u' =>
              simp only [List.cons_append, List.cons.injEq] at hsplit
              obtain ⟨rfl, rfl⟩ := hsplit
              exact ⟨u', v, rfl, by simp only [countA] at hc; omega⟩
      | f =>
        have heq : compressHist (.a :: .f :: xs) = true :: compressHist (dropLeadingF xs) := by
          simp only [compressHist, applyH1_cons_af, evalMix, mixSymToBool, List.singleton_append]
          exact congrArg (true :: ·) (compressHist_dropLeadingF xs).symm
        rw [heq]
        cases n with
        | zero =>
          rw [List.getElem!_cons_zero]
          exact ⟨fun _ => ⟨[], xs, rfl, rfl⟩, fun _ => rfl⟩
        | succ m =>
          simp only [List.getElem!_cons_succ]
          have hpos : 1 <= countA (dropLeadingF xs) := by
            rw [countA_dropLeadingF]
            simp only [countA] at hn
            omega
          rcases dropLeadingF_cases xs with hnil | ⟨w', hcons⟩
          · rw [hnil] at hpos; simp [countA] at hpos
          · rw [hcons]
            have hle : (dropLeadingF xs).length <= xs.length := length_dropLeadingF_le xs
            rw [hcons, List.length_cons] at hle
            have hlt : w'.length < len := by rw [← hw, List.length_cons]; omega
            have hm : m <= countA w' := by
              have hc : countA (dropLeadingF xs) = 1 + countA w' := by rw [hcons]; rfl
              rw [countA_dropLeadingF] at hc
              simp only [countA] at hn
              omega
            have hrec := ih w'.length hlt w' m hm rfl
            rw [hrec]
            have hdrop : HasFAtCount (.f :: xs) (m + 1) <-> HasFAtCount (dropLeadingF xs) (m + 1) := by
              rw [hasFAtCount_dropLeadingF_succ]
              constructor
              · rintro ⟨u, v, hsplit, hc⟩
                cases u with
                | nil => simp [countA] at hc
                | cons y u' =>
                  simp only [List.cons_append, List.cons.injEq] at hsplit
                  obtain ⟨rfl, rfl⟩ := hsplit
                  exact ⟨u', v, rfl, hc⟩
              · rintro ⟨u, v, hxs, hc⟩
                exact ⟨.f :: u, v, by rw [hxs]; rfl, hc⟩
            rw [hdrop, hcons]
            constructor
            · rintro ⟨u, v, hxs, hc⟩
              exact ⟨.a :: u, v, by rw [hxs]; rfl, by simp [countA, hc, Nat.add_comm]⟩
            · rintro ⟨u, v, hsplit, hc⟩
              cases u with
              | nil => simp at hsplit
              | cons y u' =>
                simp only [List.cons_append, List.cons.injEq] at hsplit
                obtain ⟨rfl, rfl⟩ := hsplit
                exact ⟨u', v, rfl, by simp only [countA] at hc; omega⟩

/-- Prefix invariance for `HasFAtCount` when `n < countA w₁`. -/
theorem hasFAtCount_append_of_lt {w₁ : List HistSym} (w₂ : List HistSym) {n : Nat}
    (hn : n < countA w₁) : HasFAtCount (w₁ ++ w₂) n <-> HasFAtCount w₁ n := by
  rw [hasFAtCount_append_iff]
  constructor
  · rintro (h | ⟨hle, _⟩)
    · exact h
    · omega
  · intro h; exact Or.inl h

/-- Prefix invariance of `[n]!` for `List Bool` on right-append when `n < xs.length`. -/
theorem boolList_getElem!_append_lt (xs ys : List Bool) {n : Nat} (hn : n < xs.length) :
    (xs ++ ys)[n]! = xs[n]! := by
  have hxy : n < (xs ++ ys).length := by rw [List.length_append]; omega
  rw [getElem!_pos (xs ++ ys) n hxy, getElem!_pos xs n hn, List.getElem_append_left hn]

-- Helper: `(List.tail (List.dropLast xs)) = List.dropLast (List.tail xs)` for any list.
private theorem tail_dropLast_eq {α : Type} : forall xs : List α,
    xs.dropLast.tail = xs.tail.dropLast
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

-- Helper: `(xs ++ ys).tail = xs.tail ++ ys` whenever `xs ≠ []`.
private theorem tail_append_ne {α : Type} {xs : List α} (ys : List α) (hne : Ne xs []) :
    (xs ++ ys).tail = xs.tail ++ ys := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons _ _ => rfl

-- Helper: `(xs ++ ys).dropLast = xs ++ ys.dropLast` whenever `ys ≠ []`.
private theorem dropLast_append_ne {α : Type} (xs : List α) {ys : List α} (hne : Ne ys []) :
    (xs ++ ys).dropLast = xs ++ ys.dropLast := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hne' : Ne (xs ++ ys) [] := List.append_ne_nil_of_right_ne_nil xs hne
    rw [List.cons_append, dropLast_cons_ne x hne', ih, List.cons_append]

-- Helper: `OptVar.eval G v = []` iff `v = none` when `OptVar.Valid G v`.
private theorem optVar_eval_eq_nil_iff {α : Type} {G : SLP α} {v : OptVar}
    (hv : OptVar.Valid G v) : OptVar.eval G v = [] <-> v = none := by
  cases v with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some i =>
    have hpos : 1 <= (G.evalVar i).length := (G.evalVar_length_eq_varLen i).symm ▸ G.varLen_pos hv
    constructor
    · intro heq; simp [OptVar.eval] at heq; rw [heq] at hpos; cases hpos
    · intro h; cases h

-- Helper: `OptVar.eval G v ≠ []` when `v = some _`.
private theorem optVar_eval_some_ne_nil {α : Type} {G : SLP α} {i : Nat}
    (hi : i < G.size) : Ne (OptVar.eval G (some i)) [] := by
  intro heq
  have h := (optVar_eval_eq_nil_iff (v := some i) hi).mp heq
  cases h

/-- Entry stored for each variable `i < G.size` during the bottom-up `applyH1` SLP compilation. -/
structure H1Entry where
  -- Does `G.evalVar i` start with `HistSym.f`?
  startsF : Bool
  -- Does `G.evalVar i` end with `HistSym.a`?
  endsA : Bool
  -- Does `HistSym.a` occur in `G.evalVar i`?
  hasA : Bool
  -- Does `HistSym.f` occur in `G.evalVar i`?
  hasF : Bool
  -- Compressed word `applyH1 (G.evalVar i)`.
  whole : OptVar
  -- Tail `(applyH1 (G.evalVar i)).tail`.
  noFirst : OptVar
  -- DropLast `(applyH1 (G.evalVar i)).dropLast`.
  noLast : OptVar
  -- Both ends dropped `(applyH1 (G.evalVar i)).tail.dropLast`.
  noBoth : OptVar
  deriving DecidableEq, Repr

/-- Output bundle from concatenating three `OptVar`s inside `G`. -/
def optConcat3 {α : Type} (G : SLP α) (x y z : OptVar)
    (hx : OptVar.Valid G x) (hy : OptVar.Valid G y) (hz : OptVar.Valid G z) :
    Subtype (fun p : Prod (SLP α) OptVar =>
      G.Extends p.1 /\ p.1.size <= G.size + 2 /\ OptVar.Valid p.1 p.2 /\
      OptVar.eval p.1 p.2 = OptVar.eval G x ++ OptVar.eval G y ++ OptVar.eval G z) :=
  let r1 := optConcat G x y hx hy
  have hs1 := optConcat_spec G x y hx hy
  let r2 := optConcat r1.1 r1.2 z hs1.2.2.1 (hz.extends hs1.1)
  have hs2 := optConcat_spec r1.1 r1.2 z hs1.2.2.1 (hz.extends hs1.1)
  ⟨r2, hs1.1.trans hs2.1, Nat.le_trans hs2.2.1 (Nat.add_le_add_right hs1.2.1 1),
    hs2.2.2.1,
    by rw [hs2.2.2.2, hs1.2.2.2, OptVar.Extends.eval_eq hs1.1 hz]⟩

/-- Result record for one `H1` rule compilation step (`<= 8` new rules). -/
structure H1StepRes (G : SLP MixSym) (w nf nl nb : List MixSym) where
  -- Updated SLP.
  slp : SLP MixSym
  -- Prefix extension proof.
  ext : G.Extends slp
  -- Rule-budget increment proof (`<= 8`).
  size_le : slp.size <= G.size + 8
  -- Compiled `whole`, `noFirst`, `noLast`, `noBoth` handles.
  whole : OptVar
  noFirst : OptVar
  noLast : OptVar
  noBoth : OptVar
  -- Validity proofs in `slp`.
  valW : OptVar.Valid slp whole
  valNF : OptVar.Valid slp noFirst
  valNL : OptVar.Valid slp noLast
  valNB : OptVar.Valid slp noBoth
  -- Exact semantic agreement.
  evalW : OptVar.eval slp whole = w
  evalNF : OptVar.eval slp noFirst = nf
  evalNL : OptVar.eval slp noLast = nl
  evalNB : OptVar.eval slp noBoth = nb

-- Helper compiling the non-merging `concat l r` step (`<= 4` rules).
private def h1StepPlain (G : SLP MixSym) (el er : H1Entry)
    (vwl : OptVar.Valid G el.whole) (vnfl : OptVar.Valid G el.noFirst)
    (vwr : OptVar.Valid G er.whole) (vnlr : OptVar.Valid G er.noLast) :
    H1StepRes G
      (el.whole.eval G ++ er.whole.eval G)
      (el.noFirst.eval G ++ er.whole.eval G)
      (el.whole.eval G ++ er.noLast.eval G)
      (el.noFirst.eval G ++ er.noLast.eval G) :=
  let r1 := optConcat G el.whole er.whole vwl vwr
  have s1 := optConcat_spec G el.whole er.whole vwl vwr
  let r2 := optConcat r1.1 el.noFirst er.whole (vnfl.extends s1.1) (vwr.extends s1.1)
  have s2 := optConcat_spec r1.1 el.noFirst er.whole (vnfl.extends s1.1) (vwr.extends s1.1)
  let e12 := s1.1.trans s2.1
  let r3 := optConcat r2.1 el.whole er.noLast (vwl.extends e12) (vnlr.extends e12)
  have s3 := optConcat_spec r2.1 el.whole er.noLast (vwl.extends e12) (vnlr.extends e12)
  let e13 := e12.trans s3.1
  let r4 := optConcat r3.1 el.noFirst er.noLast (vnfl.extends e13) (vnlr.extends e13)
  have s4 := optConcat_spec r3.1 el.noFirst er.noLast (vnfl.extends e13) (vnlr.extends e13)
  have e24 := s2.1.trans (s3.1.trans s4.1)
  have e34 := s3.1.trans s4.1
  have hsz : r4.1.size <= G.size + 8 := by
    have h1 : r1.1.size <= G.size + 1 := s1.2.1
    have h2 : r2.1.size <= r1.1.size + 1 := s2.2.1
    have h3 : r3.1.size <= r2.1.size + 1 := s3.2.1
    have h4 : r4.1.size <= r3.1.size + 1 := s4.2.1
    omega
  ⟨r4.1, e13.trans s4.1, hsz,
    r1.2, r2.2, r3.2, r4.2,
    s1.2.2.1.extends e24, s2.2.2.1.extends e34, s3.2.2.1.extends s4.1, s4.2.2.1,
    by rw [OptVar.Extends.eval_eq e24 s1.2.2.1, s1.2.2.2],
    by rw [OptVar.Extends.eval_eq e34 s2.2.2.1, s2.2.2.2,
         OptVar.Extends.eval_eq s1.1 vnfl, OptVar.Extends.eval_eq s1.1 vwr],
    by rw [OptVar.Extends.eval_eq s4.1 s3.2.2.1, s3.2.2.2,
         OptVar.Extends.eval_eq e12 vwl, OptVar.Extends.eval_eq e12 vnlr],
    by rw [s4.2.2.2, OptVar.Extends.eval_eq e13 vnfl, OptVar.Extends.eval_eq e13 vnlr]⟩

-- Helper: `(xs ++ [x]).dropLast = xs` for any list.
private theorem dropLast_append_singleton_eq {α : Type} (xs : List α) (x : α) :
    (xs ++ [x]).dropLast = xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    have hne : Ne (ys ++ [x]) [] := List.append_ne_nil_of_right_ne_nil ys (List.cons_ne_nil x [])
    rw [List.cons_append, dropLast_cons_ne y hne, ih]

-- Helper building `noFirst` in the merging `concat l r` step (`<= 2` rules).
private def h1MergeNF (G : SLP MixSym) (b1v noLastL noBothL noFirstR : OptVar)
    (vb1 : OptVar.Valid G b1v) (vnll : OptVar.Valid G noLastL)
    (vnbl : OptVar.Valid G noBothL) (vnfr : OptVar.Valid G noFirstR)
    (evB1 : OptVar.eval G b1v = [MixSym.b1])
    (hnf_l : OptVar.eval G noBothL = (OptVar.eval G noLastL).tail) :
    Subtype (fun p : Prod (SLP MixSym) OptVar =>
      G.Extends p.1 /\ p.1.size <= G.size + 2 /\ OptVar.Valid p.1 p.2 /\
      OptVar.eval p.1 p.2 = (OptVar.eval G noLastL ++ [MixSym.b1] ++ OptVar.eval G noFirstR).tail) :=
  match noLastL with
  | none =>
    ⟨(G, noFirstR), SLP.Extends.refl G, Nat.le_add_right G.size 2, vnfr, by simp [OptVar.eval]⟩
  | some d =>
    let res := optConcat3 G noBothL b1v noFirstR vnbl vb1 vnfr
    ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, by
      rw [res.2.2.2.2, evB1, hnf_l]
      have hne : Ne (OptVar.eval G (some d)) [] := optVar_eval_some_ne_nil vnll
      simp only [List.append_assoc]
      rw [tail_append_ne _ hne]⟩

-- Helper building `noLast` in the merging `concat l r` step (`<= 2` rules).
private def h1MergeNL (G : SLP MixSym) (b1v noLastL noFirstR noBothR : OptVar)
    (vb1 : OptVar.Valid G b1v) (vnll : OptVar.Valid G noLastL)
    (vnfr : OptVar.Valid G noFirstR) (vnbr : OptVar.Valid G noBothR)
    (evB1 : OptVar.eval G b1v = [MixSym.b1])
    (hnl_r : OptVar.eval G noBothR = (OptVar.eval G noFirstR).dropLast) :
    Subtype (fun p : Prod (SLP MixSym) OptVar =>
      G.Extends p.1 /\ p.1.size <= G.size + 2 /\ OptVar.Valid p.1 p.2 /\
      OptVar.eval p.1 p.2 = (OptVar.eval G noLastL ++ [MixSym.b1] ++ OptVar.eval G noFirstR).dropLast) :=
  match noFirstR with
  | none =>
    ⟨(G, noLastL), SLP.Extends.refl G, Nat.le_add_right G.size 2, vnll,
      by simp [OptVar.eval]⟩
  | some d =>
    let res := optConcat3 G noLastL b1v noBothR vnll vb1 vnbr
    ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, by
      rw [res.2.2.2.2, evB1, hnl_r]
      have hne : Ne (OptVar.eval G (some d)) [] := optVar_eval_some_ne_nil vnfr
      conv_rhs =>
        rw [List.append_assoc, List.singleton_append,
          dropLast_append_ne (OptVar.eval G noLastL) (List.cons_ne_nil MixSym.b1 _),
          dropLast_cons_ne MixSym.b1 hne]
      simp only [List.append_assoc, List.singleton_append]⟩

-- Helper building `noBoth` in the merging `concat l r` step (`<= 2` rules).
private def h1MergeNB (G : SLP MixSym) (b1v noLastL noBothL noFirstR noBothR : OptVar)
    (vb1 : OptVar.Valid G b1v) (vnll : OptVar.Valid G noLastL)
    (vnbl : OptVar.Valid G noBothL) (vnfr : OptVar.Valid G noFirstR)
    (vnbr : OptVar.Valid G noBothR) (evB1 : OptVar.eval G b1v = [MixSym.b1])
    (hnf_l : OptVar.eval G noBothL = (OptVar.eval G noLastL).tail)
    (hnl_r : OptVar.eval G noBothR = (OptVar.eval G noFirstR).dropLast) :
    Subtype (fun p : Prod (SLP MixSym) OptVar =>
      G.Extends p.1 /\ p.1.size <= G.size + 2 /\ OptVar.Valid p.1 p.2 /\
      OptVar.eval p.1 p.2 =
        (OptVar.eval G noLastL ++ [MixSym.b1] ++ OptVar.eval G noFirstR).tail.dropLast) :=
  match noLastL, noFirstR with
  | none, none =>
    ⟨(G, none), SLP.Extends.refl G, Nat.le_add_right G.size 2, trivial, by simp [OptVar.eval]⟩
  | none, some _ =>
    ⟨(G, noBothR), SLP.Extends.refl G, Nat.le_add_right G.size 2, vnbr,
      by rw [hnl_r]; simp [OptVar.eval]⟩
  | some d, none =>
    ⟨(G, noBothL), SLP.Extends.refl G, Nat.le_add_right G.size 2, vnbl, by
      have hne : Ne (OptVar.eval G (some d)) [] := optVar_eval_some_ne_nil vnll
      rw [hnf_l]
      simp only [OptVar.eval, List.append_nil]
      change (OptVar.eval G (some d)).tail = (OptVar.eval G (some d) ++ [MixSym.b1]).tail.dropLast
      rw [tail_append_ne _ hne, dropLast_append_singleton_eq]⟩
  | some d1, some d2 =>
    let res := optConcat3 G noBothL b1v noBothR vnbl vb1 vnbr
    ⟨res.1, res.2.1, res.2.2.1, res.2.2.2.1, by
      rw [res.2.2.2.2, evB1, hnf_l, hnl_r]
      have h1 : Ne (OptVar.eval G (some d1)) [] := optVar_eval_some_ne_nil vnll
      have h2 : Ne (OptVar.eval G (some d2)) [] := optVar_eval_some_ne_nil vnfr
      conv_rhs =>
        rw [List.append_assoc, tail_append_ne _ h1, List.singleton_append,
          dropLast_append_ne (OptVar.eval G (some d1)).tail (List.cons_ne_nil MixSym.b1 _),
          dropLast_cons_ne MixSym.b1 h2]
      simp only [List.append_assoc, List.singleton_append]⟩

-- Helper compiling the merging `concat l r` step (`<= 8` rules).
private def h1StepMerge (G : SLP MixSym) (idB1 : Nat) (hb1 : idB1 < G.size)
    (hB1eq : G.evalVar idB1 = [MixSym.b1])
    (el er : H1Entry)
    (vnll : OptVar.Valid G el.noLast) (vnbl : OptVar.Valid G el.noBoth)
    (vnfr : OptVar.Valid G er.noFirst) (vnbr : OptVar.Valid G er.noBoth)
    (hnf_l : OptVar.eval G el.noBoth = (OptVar.eval G el.noLast).tail)
    (hnl_r : OptVar.eval G er.noBoth = (OptVar.eval G er.noFirst).dropLast) :
    H1StepRes G
      (el.noLast.eval G ++ [MixSym.b1] ++ er.noFirst.eval G)
      ((el.noLast.eval G ++ [MixSym.b1] ++ er.noFirst.eval G).tail)
      ((el.noLast.eval G ++ [MixSym.b1] ++ er.noFirst.eval G).dropLast)
      ((el.noLast.eval G ++ [MixSym.b1] ++ er.noFirst.eval G).tail.dropLast) :=
  let b1v : OptVar := some idB1
  have vb1 : OptVar.Valid G b1v := hb1
  have evB1 : OptVar.eval G b1v = [.b1] := hB1eq
  let rw := optConcat3 G el.noLast b1v er.noFirst vnll vb1 vnfr
  let G1 := rw.1.1
  have e1 : G.Extends G1 := rw.2.1
  have evB1_1 : OptVar.eval G1 b1v = [.b1] := (OptVar.Extends.eval_eq e1 vb1).trans evB1
  have hnf1 : OptVar.eval G1 el.noBoth = (OptVar.eval G1 el.noLast).tail := by
    rw [OptVar.Extends.eval_eq e1 vnbl, OptVar.Extends.eval_eq e1 vnll, hnf_l]
  have hnl1 : OptVar.eval G1 er.noBoth = (OptVar.eval G1 er.noFirst).dropLast := by
    rw [OptVar.Extends.eval_eq e1 vnbr, OptVar.Extends.eval_eq e1 vnfr, hnl_r]
  let rnf := h1MergeNF G1 b1v el.noLast el.noBoth er.noFirst
    (vb1.extends e1) (vnll.extends e1) (vnbl.extends e1) (vnfr.extends e1) evB1_1 hnf1
  let G2 := rnf.1.1
  have e2 : G1.Extends G2 := rnf.2.1
  have e12 : G.Extends G2 := e1.trans e2
  have evB1_2 : OptVar.eval G2 b1v = [.b1] := (OptVar.Extends.eval_eq e12 vb1).trans evB1
  have hnl2 : OptVar.eval G2 er.noBoth = (OptVar.eval G2 er.noFirst).dropLast := by
    rw [OptVar.Extends.eval_eq e12 vnbr, OptVar.Extends.eval_eq e12 vnfr, hnl_r]
  let rnl := h1MergeNL G2 b1v el.noLast er.noFirst er.noBoth
    (vb1.extends e12) (vnll.extends e12) (vnfr.extends e12) (vnbr.extends e12) evB1_2 hnl2
  let G3 := rnl.1.1
  have e3 : G2.Extends G3 := rnl.2.1
  have e13 : G.Extends G3 := e12.trans e3
  have evB1_3 : OptVar.eval G3 b1v = [.b1] := (OptVar.Extends.eval_eq e13 vb1).trans evB1
  have hnf3 : OptVar.eval G3 el.noBoth = (OptVar.eval G3 el.noLast).tail := by
    rw [OptVar.Extends.eval_eq e13 vnbl, OptVar.Extends.eval_eq e13 vnll, hnf_l]
  have hnl3 : OptVar.eval G3 er.noBoth = (OptVar.eval G3 er.noFirst).dropLast := by
    rw [OptVar.Extends.eval_eq e13 vnbr, OptVar.Extends.eval_eq e13 vnfr, hnl_r]
  let rnb := h1MergeNB G3 b1v el.noLast el.noBoth er.noFirst er.noBoth
    (vb1.extends e13) (vnll.extends e13) (vnbl.extends e13) (vnfr.extends e13) (vnbr.extends e13)
    evB1_3 hnf3 hnl3
  let G4 := rnb.1.1
  have e4 : G3.Extends G4 := rnb.2.1
  have e24 : G1.Extends G4 := e2.trans (e3.trans e4)
  have e34 : G2.Extends G4 := e3.trans e4
  have hsz : G4.size <= G.size + 8 := by
    have h1 := rw.2.2.1; have h2 := rnf.2.2.1; have h3 := rnl.2.2.1; have h4 := rnb.2.2.1
    change G1.size <= G.size + 2 at h1
    change G2.size <= G1.size + 2 at h2
    change G3.size <= G2.size + 2 at h3
    change G4.size <= G3.size + 2 at h4
    omega
  ⟨G4, e13.trans e4, hsz, rw.1.2, rnf.1.2, rnl.1.2, rnb.1.2,
    rw.2.2.2.1.extends e24, rnf.2.2.2.1.extends e34, rnl.2.2.2.1.extends e4, rnb.2.2.2.1,
    by rw [OptVar.Extends.eval_eq e24 rw.2.2.2.1, rw.2.2.2.2, evB1],
    by rw [OptVar.Extends.eval_eq e34 rnf.2.2.2.1, rnf.2.2.2.2,
         OptVar.Extends.eval_eq e1 vnll, OptVar.Extends.eval_eq e1 vnfr],
    by rw [OptVar.Extends.eval_eq e4 rnl.2.2.2.1, rnl.2.2.2.2,
         OptVar.Extends.eval_eq e12 vnll, OptVar.Extends.eval_eq e12 vnfr],
    by rw [rnb.2.2.2.2, OptVar.Extends.eval_eq e13 vnll, OptVar.Extends.eval_eq e13 vnfr]⟩

/-- Initial `SLP MixSym` containing `.a` (index `0`), `.f` (index `1`), and `.b1` (index `2`). -/
def h1InitSLP : SLP MixSym :=
  (((SLP.empty MixSym).pushTerm .a).1.pushTerm .f).1.pushTerm .b1 |>.1

/-- Size and evaluation properties of `h1InitSLP`. -/
theorem h1InitSLP_spec :
    h1InitSLP.size = 3 /\
    h1InitSLP.evalVar 0 = [.a] /\
    h1InitSLP.evalVar 1 = [.f] /\
    h1InitSLP.evalVar 2 = [.b1] := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Semantic invariant for `H1Entry` at variable `i` of `G`. -/
def H1Entry.Valid (G : SLP HistSym) (Gm : SLP MixSym) (i : Nat) (e : H1Entry) : Prop :=
  OptVar.Valid Gm e.whole /\ OptVar.Valid Gm e.noFirst /\
  OptVar.Valid Gm e.noLast /\ OptVar.Valid Gm e.noBoth /\
  (e.startsF = true <-> (G.evalVar i).head? = some .f) /\
  (e.endsA = true <-> (G.evalVar i).getLast? = some .a) /\
  (e.hasA = true <-> Membership.mem (G.evalVar i) HistSym.a) /\
  (e.hasF = true <-> Membership.mem (G.evalVar i) HistSym.f) /\
  OptVar.eval Gm e.whole = applyH1 (G.evalVar i) /\
  OptVar.eval Gm e.noFirst = (applyH1 (G.evalVar i)).tail /\
  OptVar.eval Gm e.noLast = (applyH1 (G.evalVar i)).dropLast /\
  OptVar.eval Gm e.noBoth = (applyH1 (G.evalVar i)).tail.dropLast

/-- `H1Entry.Valid` is preserved along `SLP.Extends`. -/
theorem H1Entry.Valid.extends {G : SLP HistSym} {Gm1 Gm2 : SLP MixSym} (hext : Gm1.Extends Gm2)
    {i : Nat} {e : H1Entry} (h : H1Entry.Valid G Gm1 i e) :
    H1Entry.Valid G Gm2 i e := by
  refine ⟨h.1.extends hext, h.2.1.extends hext, h.2.2.1.extends hext, h.2.2.2.1.extends hext,
    h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩
  · rw [OptVar.Extends.eval_eq hext h.1]; exact h.2.2.2.2.2.2.2.2.1
  · rw [OptVar.Extends.eval_eq hext h.2.1]; exact h.2.2.2.2.2.2.2.2.2.1
  · rw [OptVar.Extends.eval_eq hext h.2.2.1]; exact h.2.2.2.2.2.2.2.2.2.2.1
  · rw [OptVar.Extends.eval_eq hext h.2.2.2.1]; exact h.2.2.2.2.2.2.2.2.2.2.2

/-- Invariant-carrying state of the bottom-up `applyH1` compiler at step `k <= G.size`. -/
structure H1State (G : SLP HistSym) (k : Nat) where
  -- Current `MixSym` SLP.
  slp : SLP MixSym
  -- Initial `3` base variables preserved (`h1InitSLP.Extends slp`).
  extInit : h1InitSLP.Extends slp
  -- Linear rule budget `slp.size <= 8 * k + 3`.
  size_le : slp.size <= 8 * k + 3
  -- Compiled table of `k` entries.
  entries : List H1Entry
  -- Exact table length.
  len_eq : entries.length = k
  -- Validity of every entry `j < k`.
  valid : forall j (hj : j < k), H1Entry.Valid G slp j (entries[j]'(len_eq.symm ▸ hj))

/-- Initial `H1State G 0`. -/
def h1InitState (G : SLP HistSym) : H1State G 0 where
  slp := h1InitSLP
  extInit := SLP.Extends.refl h1InitSLP
  size_le := Nat.le_refl 3
  entries := []
  len_eq := rfl
  valid := fun j hj => False.elim (Nat.not_lt_zero j hj)

-- Helper: pushing one `H1Entry` extends `H1State` validly.
private def h1PushEntry {G : SLP HistSym} {k : Nat} (st : H1State G k)
    (slp' : SLP MixSym) (hext : st.slp.Extends slp') (hsz : slp'.size <= 8 * (k + 1) + 3)
    (entry : H1Entry) (hvalid : H1Entry.Valid G slp' k entry) : H1State G (k + 1) where
  slp := slp'
  extInit := st.extInit.trans hext
  size_le := hsz
  entries := st.entries ++ [entry]
  len_eq := by simp [st.len_eq]
  valid := fun j hj => by
    by_cases hjk : j < k
    · have hget : (st.entries ++ [entry])[j]'(by simp [st.len_eq]; omega) =
          st.entries[j]'(st.len_eq.symm ▸ hjk) := List.getElem_append_left (st.len_eq.symm ▸ hjk)
      rw [hget]
      exact (st.valid j hjk).extends hext
    · have hjeq : j = k := by omega
      subst j
      have hget : (st.entries ++ [entry])[k]'(by simp [st.len_eq]) = entry := by
        simp [st.len_eq]
      rw [hget]
      exact hvalid

/-- Advances `H1State` across rule `k` of `G`. -/
def h1Step (G : SLP HistSym) (k : Nat) (hk : k < G.size) (st : H1State G k) : H1State G (k + 1) :=
  match hr : G.rules[k]? with
  | none => False.elim ((List.getElem?_eq_none_iff.mp hr).not_gt hk)
  | some (.term .a) =>
    have hev : G.evalVar k = [.a] := G.evalVar_term hr
    have h0 : (0 : Nat) < st.slp.size := Nat.lt_of_lt_of_le (by decide) st.extInit.size_le
    have h0e : st.slp.evalVar 0 = [.a] := (st.extInit.evalVar_eq (by decide)).trans h1InitSLP_spec.2.1
    h1PushEntry st st.slp (SLP.Extends.refl _) (by have := st.size_le; omega)
      { startsF := false, endsA := true, hasA := true, hasF := false,
        whole := some 0, noFirst := none, noLast := none, noBoth := none }
      ⟨h0, trivial, trivial, trivial,
        by simp [hev], by simp [hev], by simp [hev], by simp [hev],
        by simp [OptVar.eval, h0e, hev, applyH1],
        by simp [OptVar.eval, hev, applyH1],
        by simp [OptVar.eval, hev, applyH1],
        by simp [OptVar.eval, hev, applyH1]⟩
  | some (.term .f) =>
    have hev : G.evalVar k = [.f] := G.evalVar_term hr
    have h1 : (1 : Nat) < st.slp.size := Nat.lt_of_lt_of_le (by decide) st.extInit.size_le
    have h1e : st.slp.evalVar 1 = [.f] :=
      (st.extInit.evalVar_eq (by decide)).trans h1InitSLP_spec.2.2.1
    h1PushEntry st st.slp (SLP.Extends.refl _) (by have := st.size_le; omega)
      { startsF := true, endsA := false, hasA := false, hasF := true,
        whole := some 1, noFirst := none, noLast := none, noBoth := none }
      ⟨h1, trivial, trivial, trivial,
        by simp [hev], by simp [hev], by simp [hev], by simp [hev],
        by simp [OptVar.eval, h1e, hev, applyH1],
        by simp [OptVar.eval, hev, applyH1],
        by simp [OptVar.eval, hev, applyH1],
        by simp [OptVar.eval, hev, applyH1]⟩
  | some (.concat l r) =>
    have hwf : l < k /\ r < k := G.wf hr
    let el := st.entries[l]'(st.len_eq.symm ▸ hwf.1)
    let er := st.entries[r]'(st.len_eq.symm ▸ hwf.2)
    have hvl := st.valid l hwf.1
    have hvr := st.valid r hwf.2
    have hevk : G.evalVar k = G.evalVar l ++ G.evalVar r := G.evalVar_concat hr
    have hnel : Ne (G.evalVar l) [] := optVar_eval_some_ne_nil (Nat.lt_trans hwf.1 hk)
    have hner : Ne (G.evalVar r) [] := optVar_eval_some_ne_nil (Nat.lt_trans hwf.2 hk)
    have hnel1 : Ne (applyH1 (G.evalVar l)) [] := applyH1_ne_nil hnel
    have hner1 : Ne (applyH1 (G.evalVar r)) [] := applyH1_ne_nil hner
    have hsf : (el.startsF = true <-> (G.evalVar k).head? = some .f) := by
      rw [hevk, List.head?_append_of_ne_nil _ hnel]; exact hvl.2.2.2.2.1
    have hea : (er.endsA = true <-> (G.evalVar k).getLast? = some .a) := by
      rw [hevk, List.getLast?_append_of_ne_nil _ hner]; exact hvr.2.2.2.2.2.1
    have ha : ((el.hasA || er.hasA) = true <-> Membership.mem (G.evalVar k) HistSym.a) := by
      rw [Bool.or_eq_true, hevk, List.mem_append, hvl.2.2.2.2.2.2.1, hvr.2.2.2.2.2.2.1]
    have hf : ((el.hasF || er.hasF) = true <-> Membership.mem (G.evalVar k) HistSym.f) := by
      rw [Bool.or_eq_true, hevk, List.mem_append, hvl.2.2.2.2.2.2.2.1, hvr.2.2.2.2.2.2.2.1]
    if hm : el.endsA = true /\ er.startsF = true then
      have hb1 : (2 : Nat) < st.slp.size := Nat.lt_of_lt_of_le (by decide) st.extInit.size_le
      have hb1e : st.slp.evalVar 2 = [.b1] :=
        (st.extInit.evalVar_eq (by decide)).trans h1InitSLP_spec.2.2.2
      have hnf_l : OptVar.eval st.slp el.noBoth = (OptVar.eval st.slp el.noLast).tail := by
        rw [hvl.2.2.2.2.2.2.2.2.2.2.2, hvl.2.2.2.2.2.2.2.2.2.2.1, tail_dropLast_eq]
      have hnl_r : OptVar.eval st.slp er.noBoth = (OptVar.eval st.slp er.noFirst).dropLast := by
        rw [hvr.2.2.2.2.2.2.2.2.2.2.2, hvr.2.2.2.2.2.2.2.2.2.1]
      let res := h1StepMerge st.slp 2 hb1 hb1e el er
        hvl.2.2.1 hvl.2.2.2.1 hvr.2.1 hvr.2.2.2.1 hnf_l hnl_r
      have hla : (G.evalVar l).getLast? = some .a := hvl.2.2.2.2.2.1.mp hm.1
      have hrf : (G.evalVar r).head? = some .f := hvr.2.2.2.2.1.mp hm.2
      have hmg : applyH1 (G.evalVar k) =
          OptVar.eval st.slp el.noLast ++ [MixSym.b1] ++ OptVar.eval st.slp er.noFirst := by
        rw [hevk, applyH1_append_merge _ _ hla hrf,
          hvl.2.2.2.2.2.2.2.2.2.2.1, hvr.2.2.2.2.2.2.2.2.2.1]
      h1PushEntry st res.slp res.ext (by have := res.size_le; have := st.size_le; omega)
        { startsF := el.startsF, endsA := er.endsA, hasA := el.hasA || er.hasA,
          hasF := el.hasF || er.hasF, whole := res.whole, noFirst := res.noFirst,
          noLast := res.noLast, noBoth := res.noBoth }
        ⟨res.valW, res.valNF, res.valNL, res.valNB, hsf, hea, ha, hf,
          res.evalW.trans hmg.symm, res.evalNF.trans (congrArg List.tail hmg.symm),
          res.evalNL.trans (congrArg List.dropLast hmg.symm),
          res.evalNB.trans (congrArg (fun x => x.tail.dropLast) hmg.symm)⟩
    else
      let res := h1StepPlain st.slp el er hvl.1 hvl.2.1 hvr.1 hvr.2.2.1
      have hnm : applyH1 (G.evalVar k) =
          OptVar.eval st.slp el.whole ++ OptVar.eval st.slp er.whole := by
        rw [hevk, applyH1_append_no_merge _ _ (fun h => hm ⟨hvl.2.2.2.2.2.1.mpr h.1, hvr.2.2.2.2.1.mpr h.2⟩),
          hvl.2.2.2.2.2.2.2.2.1, hvr.2.2.2.2.2.2.2.2.1]
      have hnf' : (applyH1 (G.evalVar k)).tail =
          OptVar.eval st.slp el.noFirst ++ OptVar.eval st.slp er.whole := by
        rw [hnm, tail_append_ne _ (hvl.2.2.2.2.2.2.2.2.1.symm ▸ hnel1),
          hvl.2.2.2.2.2.2.2.2.2.1, ← hvl.2.2.2.2.2.2.2.2.1]
      have hnl' : (applyH1 (G.evalVar k)).dropLast =
          OptVar.eval st.slp el.whole ++ OptVar.eval st.slp er.noLast := by
        rw [hnm, dropLast_append_ne _ (hvr.2.2.2.2.2.2.2.2.1.symm ▸ hner1),
          hvr.2.2.2.2.2.2.2.2.2.2.1, ← hvr.2.2.2.2.2.2.2.2.1]
      have hnb' : (applyH1 (G.evalVar k)).tail.dropLast =
          OptVar.eval st.slp el.noFirst ++ OptVar.eval st.slp er.noLast := by
        rw [hnf', dropLast_append_ne _ (hvr.2.2.2.2.2.2.2.2.1.symm ▸ hner1),
          hvr.2.2.2.2.2.2.2.2.2.2.1, ← hvr.2.2.2.2.2.2.2.2.1]
      h1PushEntry st res.slp res.ext (by have := res.size_le; have := st.size_le; omega)
        { startsF := el.startsF, endsA := er.endsA, hasA := el.hasA || er.hasA,
          hasF := el.hasF || er.hasF, whole := res.whole, noFirst := res.noFirst,
          noLast := res.noLast, noBoth := res.noBoth }
        ⟨res.valW, res.valNF, res.valNL, res.valNB, hsf, hea, ha, hf,
          res.evalW.trans hnm.symm, res.evalNF.trans hnf'.symm,
          res.evalNL.trans hnl'.symm, res.evalNB.trans hnb'.symm⟩

/-- Bottom-up `applyH1` compilation loop across rules `0 .. k - 1` of `G`. -/
def h1Loop (G : SLP HistSym) : forall (k : Nat), k <= G.size → H1State G k
  | 0, _ => h1InitState G
  | k + 1, hk => h1Step G k hk (h1Loop G k (Nat.le_of_succ_le hk))

/-- Bottom-up membership table checking whether symbol `x : HistSym` occurs in `G.evalVar i`. -/
def slpMemStep (x : HistSym) (G : SLP HistSym) (tbl : List Bool) (k : Nat) : List Bool :=
  match G.rules[k]? with
  | some (.term y) => tbl ++ [decide (y = x)]
  | some (.concat l r) => tbl ++ [tbl[l]! || tbl[r]!]
  | none => tbl ++ [false]

/-- Loop running `slpMemStep` over rules `0 .. k - 1`. -/
def slpMemLoop (x : HistSym) (G : SLP HistSym) : Nat → List Bool
  | 0 => []
  | k + 1 => slpMemStep x G (slpMemLoop x G k) k

/-- Correctness of `slpMemLoop`: table has length `k` and entry `j` decides `x ∈ G.evalVar j`. -/
theorem slpMemLoop_spec (x : HistSym) (G : SLP HistSym) :
    forall (k : Nat), k <= G.size →
      (slpMemLoop x G k).length = k /\
      forall j, j < k → ((slpMemLoop x G k)[j]! = true <-> Membership.mem (G.evalVar j) x) := by
  intro k hk
  induction k with
  | zero => exact ⟨rfl, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ m ih =>
    obtain ⟨hlen, hvals⟩ := ih (Nat.le_of_succ_le hk)
    set tbl := slpMemLoop x G m
    have hm : m < G.size := hk
    cases hr : G.rules[m]? with
    | none => exact False.elim ((List.getElem?_eq_none_iff.mp hr).not_gt hm)
    | some rule =>
      have hlen' : (slpMemLoop x G (m + 1)).length = m + 1 := by
        change (slpMemStep x G tbl m).length = m + 1
        unfold slpMemStep; rw [hr]
        cases rule <;> simp [hlen]
      refine ⟨hlen', fun j hj => ?_⟩
      by_cases hjm : j < m
      · have hget : (slpMemLoop x G (m + 1))[j]! = tbl[j]! := by
          change (slpMemStep x G tbl m)[j]! = tbl[j]!
          unfold slpMemStep; rw [hr]
          cases rule <;> exact boolList_getElem!_append_lt tbl _ (hlen.symm ▸ hjm)
        rw [hget]
        exact hvals j hjm
      · have hjeq : j = m := by omega
        subst j
        have hstep_val : (slpMemStep x G tbl m)[m]! =
            match rule with | .term y => decide (y = x) | .concat l r => tbl[l]! || tbl[r]! := by
          simp only [slpMemStep, hr]
          cases rule <;> simp [hlen]
        change (slpMemStep x G tbl m)[m]! = true <-> _
        rw [hstep_val]
        cases rule with
        | term y =>
          rw [G.evalVar_term hr, List.mem_singleton, decide_eq_true_eq]
          exact ⟨Eq.symm, Eq.symm⟩
        | concat l r =>
          have hwf : l < m /\ r < m := G.wf hr
          rw [G.evalVar_concat hr, List.mem_append, Bool.or_eq_true, hvals l hwf.1, hvals r hwf.2]

instance instDecidableOptVarValid {α : Type} (G : SLP α) (v : OptVar) :
    Decidable (OptVar.Valid G v) :=
  match v with
  | none => isTrue trivial
  | some i => inferInstanceAs (Decidable (i < G.size))

/-- Single bottom-up step converting `SLP MixSym` into `SLP Bool` via `mixSymToBool`. -/
def mixToBoolStep (Gm : SLP MixSym) (st : Prod (SLP Bool) (List OptVar)) (k : Nat) :
    Prod (SLP Bool) (List OptVar) :=
  match Gm.rules[k]? with
  | some (.term .a) =>
    let r := optTerm st.1 false
    (r.1, st.2 ++ [r.2])
  | some (.term .b0) =>
    let r := optTerm st.1 false
    (r.1, st.2 ++ [r.2])
  | some (.term .b1) =>
    let r := optTerm st.1 true
    (r.1, st.2 ++ [r.2])
  | some (.term .f) => (st.1, st.2 ++ [none])
  | some (.concat l r) =>
    if hl : l < st.2.length then
      if hr : r < st.2.length then
        let vl := st.2[l]'hl; let vr := st.2[r]'hr
        if hvl : OptVar.Valid st.1 vl then
          if hvr : OptVar.Valid st.1 vr then
            let res := optConcat st.1 vl vr hvl hvr
            (res.1, st.2 ++ [res.2])
          else (st.1, st.2 ++ [none])
        else (st.1, st.2 ++ [none])
      else (st.1, st.2 ++ [none])
    else (st.1, st.2 ++ [none])
  | none => (st.1, st.2 ++ [none])

/-- Bottom-up loop compiling rules `0 .. k - 1` of `Gm` into `SLP Bool`. -/
def mixToBoolLoop (Gm : SLP MixSym) : Nat → Prod (SLP Bool) (List OptVar)
  | 0 => (SLP.empty Bool, [])
  | k + 1 => mixToBoolStep Gm (mixToBoolLoop Gm k) k

private theorem optVar_getElem!_append_lt (xs : List OptVar) (v : OptVar) {j : Nat}
    (hj : j < xs.length) : (xs ++ [v])[j]! = xs[j]! := by
  have hxy : j < (xs ++ [v]).length := by simp; omega
  rw [getElem!_pos (xs ++ [v]) j hxy, getElem!_pos xs j hj, List.getElem_append_left hj]

private theorem optVar_getElem!_append_self (xs : List OptVar) (v : OptVar) (m : Nat)
    (hm : xs.length = m) : (xs ++ [v])[m]! = v := by
  subst hm
  simp

/-- Specification for `mixToBoolLoop`: output `SLP Bool` has size `<= k`, table length `k`,
and every entry `j < k` evaluates to `evalMix (Gm.evalVar j)`. -/
theorem mixToBoolLoop_spec (Gm : SLP MixSym) :
    forall (k : Nat), k <= Gm.size →
      (mixToBoolLoop Gm k).1.size <= k /\
      (mixToBoolLoop Gm k).2.length = k /\
      forall j, j < k →
        OptVar.Valid (mixToBoolLoop Gm k).1 ((mixToBoolLoop Gm k).2[j]!) /\
        OptVar.eval (mixToBoolLoop Gm k).1 ((mixToBoolLoop Gm k).2[j]!) =
          evalMix (Gm.evalVar j) := by
  intro k hk
  induction k with
  | zero => exact ⟨Nat.le_refl 0, rfl, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ m ih =>
    obtain ⟨hsz, hlen, hvals⟩ := ih (Nat.le_of_succ_le hk)
    set st := mixToBoolLoop Gm m
    have hm : m < Gm.size := hk
    cases hr : Gm.rules[m]? with
    | none => exact False.elim ((List.getElem?_eq_none_iff.mp hr).not_gt hm)
    | some rule =>
      have hstep : st.1.Extends (mixToBoolStep Gm st m).1 /\
          (mixToBoolStep Gm st m).1.size <= st.1.size + 1 /\
          (mixToBoolStep Gm st m).2.length = m + 1 /\
          OptVar.Valid (mixToBoolStep Gm st m).1 ((mixToBoolStep Gm st m).2[m]!) /\
          OptVar.eval (mixToBoolStep Gm st m).1 ((mixToBoolStep Gm st m).2[m]!) =
            evalMix (Gm.evalVar m) /\
          (forall j, j < m → (mixToBoolStep Gm st m).2[j]! = st.2[j]!) := by
        unfold mixToBoolStep; rw [hr]
        cases rule with
        | term sym =>
          cases sym with
          | a =>
            have hs := optTerm_spec st.1 false
            refine ⟨hs.1, Nat.le_of_eq hs.2.1, by simp [hlen], ?_, ?_, fun j hj => ?_⟩
            · rw [optVar_getElem!_append_self _ _ m hlen]; exact hs.2.2.1
            · rw [optVar_getElem!_append_self _ _ m hlen, hs.2.2.2, Gm.evalVar_term hr]; rfl
            · exact optVar_getElem!_append_lt st.2 _ (hlen.symm ▸ hj)
          | b0 =>
            have hs := optTerm_spec st.1 false
            refine ⟨hs.1, Nat.le_of_eq hs.2.1, by simp [hlen], ?_, ?_, fun j hj => ?_⟩
            · rw [optVar_getElem!_append_self _ _ m hlen]; exact hs.2.2.1
            · rw [optVar_getElem!_append_self _ _ m hlen, hs.2.2.2, Gm.evalVar_term hr]; rfl
            · exact optVar_getElem!_append_lt st.2 _ (hlen.symm ▸ hj)
          | b1 =>
            have hs := optTerm_spec st.1 true
            refine ⟨hs.1, Nat.le_of_eq hs.2.1, by simp [hlen], ?_, ?_, fun j hj => ?_⟩
            · rw [optVar_getElem!_append_self _ _ m hlen]; exact hs.2.2.1
            · rw [optVar_getElem!_append_self _ _ m hlen, hs.2.2.2, Gm.evalVar_term hr]; rfl
            · exact optVar_getElem!_append_lt st.2 _ (hlen.symm ▸ hj)
          | f =>
            refine ⟨SLP.Extends.refl _, Nat.le_succ _, by simp [hlen], ?_, ?_, fun j hj => ?_⟩
            · rw [optVar_getElem!_append_self _ _ m hlen]; trivial
            · rw [optVar_getElem!_append_self _ _ m hlen, Gm.evalVar_term hr]; rfl
            · exact optVar_getElem!_append_lt st.2 _ (hlen.symm ▸ hj)
        | concat l r =>
          have hwf : l < m /\ r < m := Gm.wf hr
          have hl : l < st.2.length := hlen.symm ▸ hwf.1
          have hr' : r < st.2.length := hlen.symm ▸ hwf.2
          have hvl : OptVar.Valid st.1 (st.2[l]'hl) := by
            have := (hvals l hwf.1).1; rwa [getElem!_pos st.2 l hl] at this
          have hvr : OptVar.Valid st.1 (st.2[r]'hr') := by
            have := (hvals r hwf.2).1; rwa [getElem!_pos st.2 r hr'] at this
          simp only [hl, hr', hvl, hvr, ↓reduceDIte]
          have hs := optConcat_spec st.1 (st.2[l]'hl) (st.2[r]'hr') hvl hvr
          refine ⟨hs.1, hs.2.1, by simp [hlen], ?_, ?_, fun j hj => ?_⟩
          · rw [optVar_getElem!_append_self _ _ m hlen]; exact hs.2.2.1
          · rw [optVar_getElem!_append_self _ _ m hlen, hs.2.2.2, Gm.evalVar_concat hr, evalMix_append]
            have hel := (hvals l hwf.1).2; rw [getElem!_pos st.2 l hl] at hel
            have her := (hvals r hwf.2).2; rw [getElem!_pos st.2 r hr'] at her
            rw [hel, her]
          · exact optVar_getElem!_append_lt st.2 _ (hlen.symm ▸ hj)
      change (mixToBoolStep Gm st m).1.size <= m + 1 /\
        (mixToBoolStep Gm st m).2.length = m + 1 /\
        forall j, j < m + 1 →
          OptVar.Valid (mixToBoolStep Gm st m).1 ((mixToBoolStep Gm st m).2[j]!) /\
          OptVar.eval (mixToBoolStep Gm st m).1 ((mixToBoolStep Gm st m).2[j]!) =
            evalMix (Gm.evalVar j)
      refine ⟨by have := hstep.2.1; omega, hstep.2.2.1, fun j hj => ?_⟩
      by_cases hjm : j < m
      · rw [hstep.2.2.2.2.2 j hjm]
        exact ⟨(hvals j hjm).1.extends hstep.1,
          (OptVar.Extends.eval_eq hstep.1 (hvals j hjm).1).trans (hvals j hjm).2⟩
      · have hjeq : j = m := by omega
        subst j
        exact ⟨hstep.2.2.2.1, hstep.2.2.2.2.1⟩

-- Helper: `(repeatList xs M)[k]! = xs[k % xs.length]!` when `1 <= xs.length` and `k < M * xs.length`.
private theorem repeatList_getElem!_eq {α : Type} [Inhabited α] (xs : List α)
    (hpos : 1 <= xs.length) :
    forall (M k : Nat), k < M * xs.length →
      (repeatList xs M)[k]! = xs[k % xs.length]!
  | 0, k, hk => by simp at hk
  | m + 1, k, hk => by
    rw [repeatList]
    by_cases hkm : k < m * xs.length
    · have hlen : (repeatList xs m).length = m * xs.length := length_repeatList xs m
      have hxy : k < (repeatList xs m ++ xs).length := by
        rw [List.length_append, hlen]; omega
      rw [getElem!_pos (repeatList xs m ++ xs) k hxy,
        List.getElem_append_left (hlen.symm ▸ hkm),
        ← getElem!_pos (repeatList xs m) k (hlen.symm ▸ hkm)]
      exact repeatList_getElem!_eq xs hpos m k hkm
    · have hlen : (repeatList xs m).length = m * xs.length := length_repeatList xs m
      have hxy : k < (repeatList xs m ++ xs).length := by
        rw [Nat.succ_mul] at hk
        rw [List.length_append, hlen]
        exact hk
      have hr : k - m * xs.length < xs.length := by rw [Nat.succ_mul] at hk; omega
      have hidx : k - (repeatList xs m).length = k % xs.length := by
        have hk' : k = k - m * xs.length + m * xs.length := by omega
        rw [hlen, hk', Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr, Nat.add_sub_cancel]
      have hsub_eq : xs[k - (repeatList xs m).length]'(by omega) = xs[k % xs.length]! := by
        simp only [hidx, getElem!_pos xs (k % xs.length) (Nat.mod_lt k hpos)]
      rw [getElem!_pos (repeatList xs m ++ xs) k hxy,
        List.getElem_append_right (hlen.symm ▸ Nat.le_of_not_lt hkm)]
      exact hsub_eq

/-- Character-lookup characterization for `IndicatorPair.charAt`: for any `M` such that
`n < |P'| + M * |P''|`, `ip.charAt n` equals the `n`-th bit of `P' ++ (P'')^M`. -/
theorem indicatorPair_charAt_eq_repeat (ip : IndicatorPair) (n M : Nat)
    (hM : n < ip.pref.eval.length + M * ip.loop.eval.length) :
    ip.charAt n = (ip.pref.eval ++ repeatList ip.loop.eval M)[n]! := by
  unfold IndicatorPair.charAt
  by_cases hn : n < ip.pref.eval.length
  · simp only [hn, ↓reduceIte]
    exact (boolList_getElem!_append_lt ip.pref.eval (repeatList ip.loop.eval M) hn).symm
  · simp only [hn, ↓reduceIte]
    have hge : ip.pref.eval.length <= n := Nat.le_of_not_lt hn
    have hsub : n - ip.pref.eval.length < M * ip.loop.eval.length := by omega
    have htot : n < (ip.pref.eval ++ repeatList ip.loop.eval M).length := by
      rw [List.length_append, length_repeatList]; exact hM
    symm
    rw [getElem!_pos (ip.pref.eval ++ repeatList ip.loop.eval M) n htot,
      List.getElem_append_right hge,
      ← getElem!_pos (repeatList ip.loop.eval M) (n - ip.pref.eval.length)
        (by rw [length_repeatList]; exact hsub)]
    exact repeatList_getElem!_eq ip.loop.eval ip.loop.length_pos M (n - ip.pref.eval.length) hsub

-- Helper: `xs ++ repeatList xs m = repeatList xs (m + 1)`.
private theorem cons_repeatList_eq {α : Type} (xs : List α) (m : Nat) :
    xs ++ repeatList xs m = repeatList xs (m + 1) := by
  have h1 : xs = repeatList xs 1 := by simp [repeatList]
  conv_lhs => arg 1; rw [h1]
  rw [← repeatList_add, Nat.add_comm 1 m]

-- Helper: `evalMix` of a list containing `.a` or `.b1` is non-empty.
private theorem evalMix_ne_nil_of_mem {xs : List MixSym}
    (h : Membership.mem xs MixSym.a \/ Membership.mem xs MixSym.b1) : Ne (evalMix xs) [] := by
  induction xs with
  | nil => rcases h with h | h <;> cases h
  | cons y ys ih =>
    rcases h with h | h <;> rcases List.mem_cons.mp h with rfl | hy
    · simp [evalMix, mixSymToBool]
    · intro heq; simp [evalMix] at heq; exact ih (Or.inl hy) heq.2
    · simp [evalMix, mixSymToBool]
    · intro heq; simp [evalMix] at heq; exact ih (Or.inr hy) heq.2

-- Helper: `applyH1 w` contains `.a` or `.b1` whenever `w` contains `.a`.
private theorem applyH1_mem_a_or_b1 : forall {w : List HistSym},
    Membership.mem w HistSym.a →
    Membership.mem (applyH1 w) MixSym.a \/ Membership.mem (applyH1 w) MixSym.b1
  | [], h => by cases h
  | [.a], _ => Or.inl (by simp [applyH1])
  | .a :: .f :: _, _ => Or.inr (by simp [applyH1])
  | .a :: .a :: _, _ => Or.inl (by simp [applyH1])
  | .f :: rest, h => by
    rcases List.mem_cons.mp h with hc | hr
    · cases hc
    · rcases applyH1_mem_a_or_b1 hr with ha | hb
      · exact Or.inl (by rw [applyH1_cons_f]; exact List.mem_cons_of_mem _ ha)
      · exact Or.inr (by rw [applyH1_cons_f]; exact List.mem_cons_of_mem _ hb)

-- Helper: `(applyH1 v).length >= 2` and `applyH1 v = [.f] ++ mid ++ [.a]` when `v` starts
-- with `.f` and ends with `.a`.
private theorem applyH1_split_f_a {v : List HistSym}
    (hf : v.head? = some .f) (ha : v.getLast? = some .a) :
    applyH1 v = [.f] ++ (applyH1 v).tail.dropLast ++ [.a] := by
  have hvne : Ne v [] := by cases v <;> simp at hf ⊢
  have h1ne : Ne (applyH1 v) [] := applyH1_ne_nil hvne
  have h1f : (applyH1 v).head? = some .f := (applyH1_head?_f_iff v).mpr hf
  have h1a : (applyH1 v).getLast? = some .a := (applyH1_getLast?_a_iff v).mpr ha
  rcases h1eq : applyH1 v with _ | ⟨x, xs⟩
  · exact False.elim (h1ne h1eq)
  · rw [h1eq] at h1f h1a
    simp only [List.head?_cons, Option.some.injEq] at h1f
    subst h1f
    cases xs with
    | nil => simp at h1a
    | cons y ys =>
      have hne_y : Ne (y :: ys) [] := List.cons_ne_nil y ys
      rw [getLast?_cons_ne MixSym.f hne_y] at h1a
      have heq_y : (y :: ys).dropLast ++ [.a] = y :: ys := by
        have hgl := List.dropLast_concat_getLast hne_y
        have hlast : (y :: ys).getLast hne_y = .a := by
          have := List.getLast?_eq_some_getLast hne_y
          rw [this] at h1a
          exact Option.some.inj h1a
        rwa [hlast] at hgl
      simp only [List.tail_cons, List.singleton_append]
      exact congrArg (MixSym.f :: ·) heq_y.symm

-- Helper: `repeatList (applyH1 v) k` for Case B (`v` starts with `.f` and ends with `.a`).
private theorem applyH1_repeat_caseB {v : List HistSym}
    (hf : v.head? = some .f) (ha : v.getLast? = some .a) :
    forall k : Nat,
      applyH1 (repeatList v (k + 1)) =
        [.f] ++ repeatList ((applyH1 v).tail.dropLast ++ [.b1]) k ++
          ((applyH1 v).tail.dropLast ++ [.a])
  | 0 => by
    simp only [repeatList, List.nil_append, List.append_nil]
    exact applyH1_split_f_a hf ha
  | k + 1 => by
    have ih := applyH1_repeat_caseB hf ha k
    have hvne : Ne v [] := by cases v <;> simp at hf ⊢
    have hrep_last : (repeatList v (k + 1)).getLast? = some .a := by
      rw [repeatList, List.getLast?_append_of_ne_nil _ hvne]
      exact ha
    rw [repeatList, applyH1_append_merge _ _ hrep_last hf, ih]
    have hsplit := applyH1_split_f_a hf ha
    have htail : (applyH1 v).tail = (applyH1 v).tail.dropLast ++ [.a] := by
      conv_lhs => rw [hsplit]
      simp only [List.cons_append, List.tail_cons, List.nil_append]
    have hdrop : ([MixSym.f] ++ repeatList ((applyH1 v).tail.dropLast ++ [MixSym.b1]) k ++
        ((applyH1 v).tail.dropLast ++ [MixSym.a])).dropLast =
        [MixSym.f] ++ repeatList ((applyH1 v).tail.dropLast ++ [MixSym.b1]) k ++
          (applyH1 v).tail.dropLast := by
      rw [← List.append_assoc _ ((applyH1 v).tail.dropLast) [MixSym.a],
        dropLast_append_singleton_eq]
    rw [hdrop]
    have hfin :=
      congrArg (([MixSym.f] ++ repeatList ((applyH1 v).tail.dropLast ++ [MixSym.b1]) (k + 1)) ++ ·) htail
    simpa only [repeatList, List.append_assoc] using hfin

-- Helper: `applyH1 (repeatList v k)` for Case C (`v` does not end with `.a`).
private theorem applyH1_repeat_no_endA {v : List HistSym}
    (hna : Not (v.getLast? = some .a)) :
    forall k : Nat, applyH1 (repeatList v k) = repeatList (applyH1 v) k
  | 0 => rfl
  | k + 1 => by
    rw [← cons_repeatList_eq, applyH1_append_no_merge _ _ (fun h => hna h.1),
      applyH1_repeat_no_endA hna k, cons_repeatList_eq]

-- Helper: split a list at a member element.
private theorem list_mem_split {α : Type} {x : α} :
    ∀ {xs : List α}, Membership.mem xs x → ∃ p1 p2 : List α, xs = p1 ++ [x] ++ p2
  | [], h => by cases h
  | y :: ys, h => by
    rcases List.mem_cons.mp h with rfl | hy
    · exact ⟨[], ys, rfl⟩
    · rcases list_mem_split hy with ⟨p1, p2, hp⟩
      exact ⟨y :: p1, p2, by simp [hp]⟩

-- Helper relating `HasFAtCount (trPref ++ repeatList trLoop m)` to the `eps`-loop guard.
private theorem hasFAtCount_eps_guard_iff (trPref trLoop : List HistSym)
    (hnoa : Not (Membership.mem trLoop HistSym.a)) (n : Nat) :
    (Exists (fun m : Nat => HasFAtCount (trPref ++ repeatList trLoop m) n)) <->
      (Exists (fun m : Nat => HasFAtCount
        ((trPref ++ (if Membership.mem trLoop HistSym.f then [.f] else [])) ++
          repeatList [.a] m) n)) := by
  have hcnt0 : forall m, countA (repeatList trLoop m) = 0 := by
    have h1 : countA trLoop = 0 := by
      induction trLoop with
      | nil => rfl
      | cons x xs ih =>
        cases x with
        | a => exact False.elim (hnoa List.mem_cons_self)
        | f => exact ih (fun hm => hnoa (List.mem_cons_of_mem _ hm))
    intro m; rw [countA_repeatList, h1, Nat.mul_zero]
  have hnoA_rep : forall (m : Nat), Not (Membership.mem (repeatList [HistSym.a] m) HistSym.f) := by
    intro m
    induction m with
    | zero => simp [repeatList]
    | succ k ih =>
      rw [repeatList, List.mem_append]
      rintro (h1 | h2)
      · exact ih h1
      · simp at h2
  constructor
  · rintro ⟨m, hm⟩
    rw [hasFAtCount_append_iff] at hm
    rcases hm with hp | ⟨hle, ⟨u, v, heq, hcu⟩⟩
    · refine ⟨0, ?_⟩
      let tail := (if Membership.mem trLoop HistSym.f then [HistSym.f] else []) ++ repeatList [.a] 0
      simpa only [List.append_assoc] using hp.append_right tail
    · have hct_u : countA u = 0 := by
        have hsum : countA (u ++ [.f] ++ v) = 0 := heq ▸ hcnt0 m
        rw [countA_append, countA_append] at hsum
        omega
      have hn : n = countA trPref := by omega
      have hfm : Membership.mem trLoop HistSym.f := by
        have hmem_rep : Membership.mem (repeatList trLoop m) HistSym.f := by
          rw [heq]; simp
        clear hcu heq hle
        induction m with
        | zero => simp [repeatList] at hmem_rep
        | succ m' ih =>
          rw [repeatList, List.mem_append] at hmem_rep
          rcases hmem_rep with h1 | h2
          · exact ih h1
          · exact h2
      refine ⟨0, ?_⟩
      simp only [hfm, ↓reduceIte, repeatList, List.append_nil]
      exact (hasFAtCount_append_iff trPref [.f] n).mpr
        (Or.inr ⟨Nat.le_of_eq hn.symm, ⟨[], [], rfl, by simp [countA, hn]⟩⟩)
  · rintro ⟨m, hm⟩
    rw [hasFAtCount_append_iff] at hm
    rcases hm with hp | ⟨_, ⟨u, v, heq, _⟩⟩
    · rw [hasFAtCount_append_iff] at hp
      rcases hp with hp1 | ⟨hle1, ⟨u1, v1, heq1, hcu1⟩⟩
      · exact ⟨0, by simpa [repeatList] using hp1⟩
      · by_cases hf : Membership.mem trLoop HistSym.f
        · simp only [hf, ↓reduceIte] at heq1
          cases u1 with
          | nil =>
            rcases list_mem_split hf with ⟨p1, p2, htr⟩
            have hcp1 : countA p1 = 0 := by
              have hle : countA p1 <= countA trLoop := by
                rw [htr, countA_append, countA_append]; omega
              have h0 := hcnt0 1; simp [repeatList] at h0; omega
            refine ⟨1, (hasFAtCount_append_iff trPref (repeatList trLoop 1) n).mpr
              (Or.inr ⟨hle1, p1, p2, by simp [repeatList, htr], by
                simp only [countA] at hcu1; omega⟩)⟩
          | cons y ys =>
            have hlen := congrArg List.length heq1
            simp at hlen
        · simp only [hf] at heq1
          have hlen := congrArg List.length heq1
          simp at hlen
    · exact False.elim (hnoA_rep m (by rw [heq]; simp))

-- Helper: `HasFAtCount (u ++ repeatList v m) n` stabilizes at `m = n + 1` whenever `1 <= countA v`.
private theorem hasFAtCount_exists_iff_fixed (u v : List HistSym) (hv : 1 <= countA v) (n : Nat) :
    (Exists (fun m : Nat => HasFAtCount (u ++ repeatList v m) n)) <->
      HasFAtCount (u ++ repeatList v (n + 1)) n := by
  constructor
  · rintro ⟨m, hm⟩
    by_cases hle : m <= n + 1
    · have heq : repeatList v (n + 1) = repeatList v m ++ repeatList v (n + 1 - m) := by
        rw [← repeatList_add, show m + (n + 1 - m) = n + 1 from by omega]
      rw [heq, ← List.append_assoc]
      exact hm.append_right _
    · have hlt : n + 1 < m := by omega
      have heq : repeatList v m = repeatList v (n + 1) ++ repeatList v (m - (n + 1)) := by
        rw [← repeatList_add, show (n + 1) + (m - (n + 1)) = m from by omega]
      rw [heq, ← List.append_assoc] at hm
      have hcnt : n < countA (u ++ repeatList v (n + 1)) := by
        rw [countA_append, countA_repeatList]
        have hmul : n + 1 <= (n + 1) * countA v := Nat.le_mul_of_pos_right (n + 1) hv
        omega
      exact (hasFAtCount_append_of_lt _ hcnt).mp hm
  · intro h; exact ⟨n + 1, h⟩

/-- **Lemma 3 (Transcript-to-Indicator-Pair Compilation, Section 4.2, with `[ChistikovM14-E1]`
repairs):** Converts any `(G, pref, loop)` over `{a, f}` into a binary `IndicatorPair` `ip` of
size `<= 16 * G.size + 76` accepting `a^n` iff `pref · loop^omega` contains `.f` at `a`-count `n`. -/
def lemma3_trans_to_char (G : SLP HistSym) (pref loop : OptVar)
    (hp : OptVar.Valid G pref) (hl : OptVar.Valid G loop) :
    Subtype (fun ip : IndicatorPair =>
      ip.size <= 16 * G.size + 76 /\
      forall n : Nat, ip.Accepts n <->
        Exists (fun m : Nat => HasFAtCount (OptVar.eval G pref ++ repeatList (OptVar.eval G loop) m) n)) := by
  let memA := slpMemLoop .a G G.size
  let memF := slpMemLoop .f G G.size
  have hmemA := slpMemLoop_spec .a G G.size (Nat.le_refl _)
  have hmemF := slpMemLoop_spec .f G G.size (Nat.le_refl _)
  let hasALoop : Bool := match loop with | none => false | some i => memA[i]!
  let hasFLoop : Bool := match loop with | none => false | some i => memF[i]!
  have hA_iff : hasALoop = true <-> Membership.mem (OptVar.eval G loop) HistSym.a := by
    cases loop with
    | none =>
      simp only [hasALoop, OptVar.eval]
      constructor
      · intro h; cases h
      · intro h; cases h
    | some i =>
      simp only [hasALoop, OptVar.eval]
      exact hmemA.2 i hl
  have hF_iff : hasFLoop = true <-> Membership.mem (OptVar.eval G loop) HistSym.f := by
    cases loop with
    | none =>
      simp only [hasFLoop, OptVar.eval]
      constructor
      · intro h; cases h
      · intro h; cases h
    | some i =>
      simp only [hasFLoop, OptVar.eval]
      exact hmemF.2 i hl
  -- Step 1: extend `G` with sentinel `.a`, optional `.f` (`eps`-loop), and guarded loop `.a`.
  let ra := optTerm G .a; have sa := optTerm_spec G .a
  let rf := optTerm ra.1 .f; have sf := optTerm_spec ra.1 .f
  have e0f : G.Extends rf.1 := sa.1.trans sf.1
  let pSent1 := optConcat rf.1 ra.2 pref (sa.2.2.1.extends sf.1) (hp.extends e0f)
  have sp1 := optConcat_spec rf.1 ra.2 pref (sa.2.2.1.extends sf.1) (hp.extends e0f)
  have e0p1 : G.Extends pSent1.1 := e0f.trans sp1.1
  let tailF : OptVar := if !hasALoop && hasFLoop then rf.2 else none
  have htf_val : OptVar.Valid pSent1.1 tailF := by
    by_cases hcond : !hasALoop && hasFLoop
    · simp [tailF, hcond]; exact sf.2.2.1.extends sp1.1
    · simp [tailF, hcond]; trivial
  let pSent2 := optConcat pSent1.1 pSent1.2 tailF sp1.2.2.1 htf_val
  have sp2 := optConcat_spec pSent1.1 pSent1.2 tailF sp1.2.2.1 htf_val
  have e0p2 : G.Extends pSent2.1 := e0p1.trans sp2.1
  let rootLVar : OptVar := if hasALoop then loop else ra.2
  have hl_val : OptVar.Valid pSent2.1 rootLVar := by
    by_cases ha : hasALoop
    · simp [rootLVar, ha]; exact hl.extends e0p2
    · simp [rootLVar, ha]; exact sa.2.2.1.extends (sf.1.trans (sp1.1.trans sp2.1))
  have hp_ne : OptVar.eval pSent2.1 pSent2.2 ≠ [] := by
    rw [sp2.2.2.2, sp1.2.2.2, OptVar.Extends.eval_eq sf.1 sa.2.2.1, sa.2.2.2]
    simp
  have hl_ne : OptVar.eval pSent2.1 rootLVar ≠ [] := by
    by_cases ha : hasALoop
    · simp [rootLVar, ha]
      rw [OptVar.Extends.eval_eq e0p2 hl]
      intro heq; have hm := hA_iff.mp ha; rw [heq] at hm; cases hm
    · simp [rootLVar, ha]
      rw [OptVar.Extends.eval_eq (sf.1.trans (sp1.1.trans sp2.1)) sa.2.2.1, sa.2.2.2]
      simp
  let unpackVar (Gcur : SLP HistSym) (v : OptVar) (hne : OptVar.eval Gcur v ≠ []) :
      Subtype (fun idx : Nat => v = some idx) :=
    match v with
    | none => False.elim (hne rfl)
    | some idx => ⟨idx, rfl⟩
  let rootPPack := unpackVar pSent2.1 pSent2.2 hp_ne
  let rootLPack := unpackVar pSent2.1 rootLVar hl_ne
  let rootP := rootPPack.1
  let rootL := rootLPack.1
  have hrootP_eq : pSent2.2 = some rootP := rootPPack.2
  have hrootL_eq : rootLVar = some rootL := rootLPack.2
  have hrootP_lt : rootP < pSent2.1.size := by
    have hv : OptVar.Valid pSent2.1 pSent2.2 := sp2.2.2.1
    rw [hrootP_eq] at hv; exact hv
  have hrootL_lt : rootL < pSent2.1.size := by
    have hv : OptVar.Valid pSent2.1 rootLVar := hl_val
    rw [hrootL_eq] at hv; exact hv
  have hG1_sz : pSent2.1.size <= G.size + 4 := by
    have h1 : ra.1.size = G.size + 1 := sa.2.1
    have h2 : rf.1.size = ra.1.size + 1 := sf.2.1
    have h3 : pSent1.1.size <= rf.1.size + 1 := sp1.2.1
    have h4 : pSent2.1.size <= pSent1.1.size + 1 := sp2.2.1
    omega
  -- Step 2: run `h1Loop` on `G1 := pSent2.1`.
  let G1 := pSent2.1
  let h1St := h1Loop G1 G1.size (Nat.le_refl _)
  let ep := h1St.entries[rootP]'(h1St.len_eq.symm ▸ hrootP_lt)
  let el := h1St.entries[rootL]'(h1St.len_eq.symm ▸ hrootL_lt)
  have hvP := h1St.valid rootP hrootP_lt
  have hvL := h1St.valid rootL hrootL_lt
  have hb1 : OptVar.Valid h1St.slp (some 2) := Nat.lt_of_lt_of_le (by decide) h1St.extInit.size_le
  have hb1_eq : h1St.slp.evalVar 2 = [MixSym.b1] :=
    (h1St.extInit.evalVar_eq (by decide)).trans h1InitSLP_spec.2.2.2
  -- Step 3: construct `(uMix, vMix)` across the 3 junction cases (`<= 3` new rules).
  let jRes : Subtype (fun p : Prod (SLP MixSym) (Prod OptVar OptVar) =>
      h1St.slp.Extends p.1 /\ p.1.size <= h1St.slp.size + 3 /\
      OptVar.Valid p.1 p.2.1 /\ OptVar.Valid p.1 p.2.2 /\
      ((!el.startsF ->
        OptVar.eval p.1 p.2.1 = OptVar.eval h1St.slp ep.whole /\
        OptVar.eval p.1 p.2.2 = OptVar.eval h1St.slp el.whole) /\
       (el.startsF && el.endsA ->
        OptVar.eval p.1 p.2.2 = OptVar.eval h1St.slp el.noBoth ++ [MixSym.b1] /\
        OptVar.eval p.1 p.2.1 =
          if ep.endsA then OptVar.eval h1St.slp ep.noLast ++ [MixSym.b1]
          else OptVar.eval h1St.slp ep.whole) /\
       (el.startsF && !el.endsA ->
        OptVar.eval p.1 p.2.2 = OptVar.eval h1St.slp el.whole /\
        OptVar.eval p.1 p.2.1 =
          if ep.endsA then OptVar.eval h1St.slp ep.noLast ++ [MixSym.b1] ++ OptVar.eval h1St.slp el.noFirst
          else OptVar.eval h1St.slp ep.whole))) :=
    if hsf : !el.startsF then
      ⟨(h1St.slp, ep.whole, el.whole), SLP.Extends.refl _, Nat.le_add_right _ 3,
        hvP.1, hvL.1,
        ⟨fun _ => ⟨rfl, rfl⟩,
         fun h => by cases h1 : el.startsF <;> simp_all,
         fun h => by cases h1 : el.startsF <;> simp_all⟩⟩
    else if hea : el.endsA then
      let rv := optConcat h1St.slp el.noBoth (some 2) hvL.2.2.2.1 hb1
      have sv := optConcat_spec h1St.slp el.noBoth (some 2) hvL.2.2.2.1 hb1
      if hepa : ep.endsA then
        let ru := optConcat rv.1 ep.noLast (some 2) (hvP.2.2.1.extends sv.1) (hb1.extends sv.1)
        have su := optConcat_spec rv.1 ep.noLast (some 2) (hvP.2.2.1.extends sv.1) (hb1.extends sv.1)
        ⟨(ru.1, ru.2, rv.2), sv.1.trans su.1,
          Nat.le_trans su.2.1 (Nat.le_trans (Nat.add_le_add_right sv.2.1 1) (Nat.le_add_right _ 1)),
          su.2.2.1, sv.2.2.1.extends su.1,
          ⟨fun h => False.elim (hsf h),
           ⟨fun _ => ⟨by
             rw [OptVar.Extends.eval_eq su.1 sv.2.2.1, sv.2.2.2]
             exact congrArg _ hb1_eq,
             by
             simp only [hepa, ↓reduceIte]
             rw [su.2.2.2, OptVar.Extends.eval_eq sv.1 hvP.2.2.1, OptVar.Extends.eval_eq sv.1 hb1]
             exact congrArg _ hb1_eq⟩,
            fun h => by cases h1 : el.endsA <;> simp_all⟩⟩⟩
      else
        ⟨(rv.1, ep.whole, rv.2), sv.1,
          Nat.le_trans sv.2.1 (Nat.le_add_right _ 2),
          hvP.1.extends sv.1, sv.2.2.1,
          ⟨fun h => False.elim (hsf h),
           ⟨fun _ => ⟨by
             rw [sv.2.2.2, OptVar.Extends.eval_eq (SLP.Extends.refl _) hb1]
             exact congrArg _ hb1_eq,
             by
             simp only [hepa, Bool.false_eq_true, ↓reduceIte]
             exact OptVar.Extends.eval_eq sv.1 hvP.1⟩,
            fun h => by cases h1 : el.endsA <;> simp_all⟩⟩⟩
    else
      if hepa : ep.endsA then
        let ru := optConcat3 h1St.slp ep.noLast (some 2) el.noFirst hvP.2.2.1 hb1 hvL.2.1
        ⟨(ru.1.1, ru.1.2, el.whole), ru.2.1,
          Nat.le_trans ru.2.2.1 (Nat.le_add_right _ 1),
          ru.2.2.2.1, hvL.1.extends ru.2.1,
          ⟨fun h => False.elim (hsf h),
           ⟨fun h => by cases h1 : el.endsA <;> simp_all,
            fun _ => ⟨OptVar.Extends.eval_eq ru.2.1 hvL.1,
              by
              simp only [hepa, ↓reduceIte]
              rw [ru.2.2.2.2]
              exact congrArg
                (fun x => OptVar.eval h1St.slp ep.noLast ++ x ++ OptVar.eval h1St.slp el.noFirst)
                hb1_eq⟩⟩⟩⟩
      else
        ⟨(h1St.slp, ep.whole, el.whole), SLP.Extends.refl _, Nat.le_add_right _ 3,
          hvP.1, hvL.1,
          ⟨fun h => False.elim (hsf h),
           ⟨fun h => by cases h1 : el.endsA <;> simp_all,
            fun _ => ⟨rfl, by simp only [hepa, Bool.false_eq_true, ↓reduceIte]⟩⟩⟩⟩
  -- Step 4: compile `Gm := jRes.1.1` into `SLP Bool` via `mixToBoolLoop`.
  let Gm := jRes.1.1
  let uMix := jRes.1.2.1
  let vMix := jRes.1.2.2
  let mb := mixToBoolLoop Gm Gm.size
  have hmb := mixToBoolLoop_spec Gm Gm.size (Nat.le_refl _)
  let Gb := mb.1
  let mapVar : OptVar → OptVar
    | none => none
    | some i => mb.2[i]!
  have hmap : forall v, OptVar.Valid Gm v →
      OptVar.Valid Gb (mapVar v) /\ OptVar.eval Gb (mapVar v) = evalMix (OptVar.eval Gm v) := by
    intro v hv; cases v with
    | none => exact ⟨trivial, rfl⟩
    | some i => exact hmb.2.2 i hv
  let uBool := mapVar uMix
  let vBool := mapVar vMix
  have huSpec := hmap uMix jRes.2.2.2.1
  have hvSpec := hmap vMix jRes.2.2.2.2.1
  -- Establish non-emptiness of `uBool` and `vBool`.
  have hu_eval : G1.evalVar rootP =
      HistSym.a :: (OptVar.eval G pref ++ if !hasALoop && hasFLoop then [HistSym.f] else []) := by
    change OptVar.eval G1 (some rootP) = _
    rw [← hrootP_eq, sp2.2.2.2, sp1.2.2.2,
      OptVar.Extends.eval_eq sf.1 sa.2.2.1, sa.2.2.2,
      OptVar.Extends.eval_eq e0f hp]
    by_cases hc : !hasALoop && hasFLoop
    · simp only [tailF, hc, ↓reduceIte]
      rw [OptVar.Extends.eval_eq sp1.1 sf.2.2.1, sf.2.2.2]
      simp only [List.cons_append, List.nil_append]
    · simp [tailF, hc, OptVar.eval]
  have hv_eval : G1.evalVar rootL = if hasALoop then OptVar.eval G loop else [HistSym.a] := by
    change OptVar.eval G1 (some rootL) = _
    rw [← hrootL_eq]
    by_cases ha : hasALoop
    · simp [rootLVar, ha]
      exact OptVar.Extends.eval_eq e0p2 hl
    · simp [rootLVar, ha]
      rw [OptVar.Extends.eval_eq (sf.1.trans (sp1.1.trans sp2.1)) sa.2.2.1, sa.2.2.2]
  have hv_memA : Membership.mem (G1.evalVar rootL) HistSym.a := by
    rw [hv_eval]
    by_cases ha : hasALoop
    · simp [ha, hA_iff.mp ha]
    · simp [ha]
  have hu_memA : Membership.mem (G1.evalVar rootP) HistSym.a := by rw [hu_eval]; exact List.mem_cons_self
  have hu_ne : OptVar.eval Gb uBool ≠ [] := by
    rw [huSpec.2]
    by_cases hsf : !el.startsF
    · rw [(jRes.2.2.2.2.2.1 hsf).1, hvP.2.2.2.2.2.2.2.2.1]
      exact evalMix_ne_nil_of_mem (applyH1_mem_a_or_b1 hu_memA)
    · by_cases hea : el.endsA
      · have hcond : (el.startsF && el.endsA) = true := by
          cases h1 : el.startsF <;> simp_all
        rw [(jRes.2.2.2.2.2.2.1 hcond).2]
        by_cases hepa : ep.endsA
        · simp [hepa]; exact evalMix_ne_nil_of_mem (Or.inr (by simp))
        · simp only [hepa, Bool.false_eq_true, ↓reduceIte]
          rw [hvP.2.2.2.2.2.2.2.2.1]
          exact evalMix_ne_nil_of_mem (applyH1_mem_a_or_b1 hu_memA)
      · have hcond : (el.startsF && !el.endsA) = true := by
          cases h1 : el.startsF <;> cases h2 : el.endsA <;> simp_all
        rw [(jRes.2.2.2.2.2.2.2 hcond).2]
        by_cases hepa : ep.endsA
        · simp [hepa]; exact evalMix_ne_nil_of_mem (Or.inr (by simp))
        · simp only [hepa, Bool.false_eq_true, ↓reduceIte]
          rw [hvP.2.2.2.2.2.2.2.2.1]
          exact evalMix_ne_nil_of_mem (applyH1_mem_a_or_b1 hu_memA)
  have hv_ne : OptVar.eval Gb vBool ≠ [] := by
    rw [hvSpec.2]
    by_cases hsf : !el.startsF
    · rw [(jRes.2.2.2.2.2.1 hsf).2, hvL.2.2.2.2.2.2.2.2.1]
      exact evalMix_ne_nil_of_mem (applyH1_mem_a_or_b1 hv_memA)
    · by_cases hea : el.endsA
      · have hcond : (el.startsF && el.endsA) = true := by
          cases h1 : el.startsF <;> simp_all
        rw [(jRes.2.2.2.2.2.2.1 hcond).1]
        exact evalMix_ne_nil_of_mem (Or.inr (by simp))
      · have hcond : (el.startsF && !el.endsA) = true := by
          cases h1 : el.startsF <;> cases h2 : el.endsA <;> simp_all
        rw [(jRes.2.2.2.2.2.2.2 hcond).1, hvL.2.2.2.2.2.2.2.2.1]
        exact evalMix_ne_nil_of_mem (applyH1_mem_a_or_b1 hv_memA)
  let unpackBool (Gcur : SLP Bool) (v : OptVar) (hne : OptVar.eval Gcur v ≠ []) :
      Subtype (fun idx : Nat => v = some idx) :=
    match v with
    | none => False.elim (hne rfl)
    | some idx => ⟨idx, rfl⟩
  let rPPack := unpackBool Gb uBool hu_ne
  let rLPack := unpackBool Gb vBool hv_ne
  let rP := rPPack.1
  let rL := rLPack.1
  have hrP_eq : uBool = some rP := rPPack.2
  have hrL_eq : vBool = some rL := rLPack.2
  have hrP_lt : rP < Gb.size := by
    have hv : OptVar.Valid Gb uBool := huSpec.1
    rw [hrP_eq] at hv; exact hv
  have hrL_lt : rL < Gb.size := by
    have hv : OptVar.Valid Gb vBool := hvSpec.1
    rw [hrL_eq] at hv; exact hv
  let ip : IndicatorPair :=
    { pref := { slp := Gb, root := rP, root_lt := hrP_lt }
      loop := { slp := Gb, root := rL, root_lt := hrL_lt } }
  have hip_sz : ip.size <= 16 * G.size + 76 := by
    have hgb : Gb.size <= Gm.size := hmb.1
    have hgm : Gm.size <= h1St.slp.size + 3 := jRes.2.2.1
    have hh1 : h1St.slp.size <= 8 * G1.size + 3 := h1St.size_le
    have hg1 : G1.size <= G.size + 4 := hG1_sz
    change Gb.size + Gb.size <= 16 * G.size + 76
    omega
  refine ⟨ip, hip_sz, fun n => ?_⟩
  -- Equivalence of `ip.Accepts n` and `HasFAtCount` over `(G1.evalVar rootP, G1.evalVar rootL)`.
  have hip_pref_eq : ip.pref.eval = evalMix (OptVar.eval Gm uMix) := by
    have heq : OptVar.eval Gb uBool = evalMix (OptVar.eval Gm uMix) := huSpec.2
    rw [hrP_eq] at heq; exact heq
  have hip_loop_eq : ip.loop.eval = evalMix (OptVar.eval Gm vMix) := by
    have heq : OptVar.eval Gb vBool = evalMix (OptVar.eval Gm vMix) := hvSpec.2
    rw [hrL_eq] at heq; exact heq
  have h1_cntA_v : 1 <= countA (G1.evalVar rootL) := by
    have hmem : Membership.mem (G1.evalVar rootL) HistSym.a := hv_memA
    generalize G1.evalVar rootL = wL at hmem ⊢
    induction wL with
    | nil => cases hmem
    | cons x xs ih =>
      cases x with
      | a => simp [countA]
      | f =>
        rcases List.mem_cons.mp hmem with h1 | h2
        · cases h1
        · exact ih h2
  have h_guard : (Exists (fun m : Nat =>
      HasFAtCount (OptVar.eval G pref ++ repeatList (OptVar.eval G loop) m) n)) <->
      (Exists (fun m : Nat => HasFAtCount ((G1.evalVar rootP).tail ++ repeatList (G1.evalVar rootL) m) n)) := by
    rw [hu_eval, hv_eval]
    by_cases ha : hasALoop
    · simp [ha]
    · have hfa : hasALoop = false := Bool.eq_false_iff.mpr ha
      simp [hfa]
      have hnoa : Not (Membership.mem (OptVar.eval G loop) HistSym.a) := fun hm => ha (hA_iff.mpr hm)
      rw [hasFAtCount_eps_guard_iff _ _ hnoa n]
      simp [hF_iff]
  rw [h_guard, hasFAtCount_exists_iff_fixed _ _ h1_cntA_v n]
  have hlen_M : n < countA ((G1.evalVar rootP).tail ++ repeatList (G1.evalVar rootL) (n + 1)) := by
    rw [countA_append, countA_repeatList]
    have hmul : n + 1 <= (n + 1) * countA (G1.evalVar rootL) := Nat.le_mul_of_pos_right (n + 1) h1_cntA_v
    omega
  have h_fixed_eq : HasFAtCount ((G1.evalVar rootP).tail ++ repeatList (G1.evalVar rootL) (n + 1)) n <->
      HasFAtCount ((G1.evalVar rootP).tail ++ repeatList (G1.evalVar rootL) (n + 2)) n := by
    conv_rhs => rw [show n + 2 = (n + 1) + 1 from rfl, repeatList, ← List.append_assoc]
    exact (hasFAtCount_append_of_lt (G1.evalVar rootL) hlen_M).symm
  rw [h_fixed_eq]
  have hcnt_M2 : n <= countA ((G1.evalVar rootP).tail ++ repeatList (G1.evalVar rootL) (n + 2)) := by
    rw [countA_append, countA_repeatList]
    have hmul : n + 2 <= (n + 2) * countA (G1.evalVar rootL) := Nat.le_mul_of_pos_right (n + 2) h1_cntA_v
    omega
  rw [← compressHist_cons_a_getElem!_iff _ n hcnt_M2]
  have hcons_u : HistSym.a :: ((G1.evalVar rootP).tail ++ repeatList (G1.evalVar rootL) (n + 2)) =
      G1.evalVar rootP ++ repeatList (G1.evalVar rootL) (n + 2) := by
    rw [hu_eval]; rfl
  rw [hcons_u]
  have hchar : ip.Accepts n <->
      (ip.pref.eval ++ repeatList ip.loop.eval (n + 2))[n]! = true := by
    have hM : n < ip.pref.eval.length + (n + 2) * ip.loop.eval.length := by
      have hp1 := ip.pref.length_pos; have hl1 := ip.loop.length_pos
      have hmul : n + 2 <= (n + 2) * ip.loop.eval.length := Nat.le_mul_of_pos_right (n + 2) hl1
      omega
    exact (congrArg (· = true) (indicatorPair_charAt_eq_repeat ip n (n + 2) hM)).to_iff
  rw [hchar]
  have h_pref_len : n < (ip.pref.eval ++ repeatList ip.loop.eval (n + 1)).length := by
    rw [List.length_append, length_repeatList]
    have hp1 := ip.pref.length_pos
    have hl1 := ip.loop.length_pos
    have hmul : n + 1 <= (n + 1) * ip.loop.eval.length := Nat.le_mul_of_pos_right (n + 1) hl1
    omega
  have hrhs_pref :
      (ip.pref.eval ++ repeatList ip.loop.eval (n + 2))[n]! =
        (ip.pref.eval ++ repeatList ip.loop.eval (n + 1))[n]! := by
    conv_lhs => rw [show n + 2 = (n + 1) + 1 from rfl, repeatList, ← List.append_assoc]
    exact boolList_getElem!_append_lt _ _ h_pref_len
  -- Match the `n`-th bit across the 3 junction cases.
  by_cases hsf : !el.startsF
  · have hnf : Not ((G1.evalVar rootL).head? = some .f) := fun hf => by
      have ht : el.startsF = true := hvL.2.2.2.2.1.mpr hf
      rw [ht] at hsf
      cases hsf
    have hcase : applyH1 (G1.evalVar rootP ++ repeatList (G1.evalVar rootL) (n + 2)) =
        applyH1 (G1.evalVar rootP) ++ repeatList (applyH1 (G1.evalVar rootL)) (n + 2) := by
      clear hchar hcons_u hcnt_M2 hlen_M h_fixed_eq h_guard h_pref_len hrhs_pref
      induction (n + 2) with
      | zero => simp [repeatList]
      | succ k ih =>
        rw [repeatList, ← List.append_assoc,
          applyH1_append_no_merge _ _ (fun h => hnf h.2), ih, repeatList, List.append_assoc]
    have hcmp : compressHist (G1.evalVar rootP ++ repeatList (G1.evalVar rootL) (n + 2)) =
        ip.pref.eval ++ repeatList ip.loop.eval (n + 2) := by
      rw [hip_pref_eq, hip_loop_eq, (jRes.2.2.2.2.2.1 hsf).1, (jRes.2.2.2.2.2.1 hsf).2,
        hvP.2.2.2.2.2.2.2.2.1, hvL.2.2.2.2.2.2.2.2.1, compressHist, hcase, evalMix_append]
      congr 1
      induction (n + 2) with
      | zero => rfl
      | succ k ih => simp [repeatList, evalMix_append, ih]
    rw [hcmp]
  · have hfl : (G1.evalVar rootL).head? = some .f :=
      hvL.2.2.2.2.1.mp (by cases hs : el.startsF <;> simp [hs] at hsf ⊢)
    have hrep_f : (repeatList (G1.evalVar rootL) (n + 2)).head? = some .f := by
      rw [← cons_repeatList_eq,
        List.head?_append_of_ne_nil _ (by cases h : G1.evalVar rootL <;> simp [h] at hfl ⊢)]
      exact hfl
    have evalMix_repeat : forall (xs : List MixSym) (m : Nat),
        evalMix (repeatList xs m) = repeatList (evalMix xs) m := by
      intro xs m; induction m with
      | zero => rfl
      | succ k ih => simp only [repeatList, evalMix_append, ih]
    by_cases hea : el.endsA
    · have hal : (G1.evalVar rootL).getLast? = some .a := hvL.2.2.2.2.2.1.mp hea
      have hcond : (el.startsF && el.endsA) = true := by
        cases hs : el.startsF <;> simp [hs] at hsf; simp [hea]
      have hB := applyH1_repeat_caseB hfl hal (n + 1)
      have hvM : OptVar.eval Gm vMix = (applyH1 (G1.evalVar rootL)).tail.dropLast ++ [MixSym.b1] := by
        rw [(jRes.2.2.2.2.2.2.1 hcond).1, hvL.2.2.2.2.2.2.2.2.2.2.2]
      have hu_pref_eq :
          compressHist (G1.evalVar rootP ++ repeatList (G1.evalVar rootL) (n + 2)) =
            (ip.pref.eval ++ repeatList ip.loop.eval (n + 1)) ++
              evalMix ((applyH1 (G1.evalVar rootL)).tail.dropLast ++ [MixSym.a]) := by
        rw [hip_pref_eq, hip_loop_eq, hvM, compressHist]
        by_cases hepa : ep.endsA
        · have hap : (G1.evalVar rootP).getLast? = some .a := hvP.2.2.2.2.2.1.mp hepa
          have huM : OptVar.eval Gm uMix = (applyH1 (G1.evalVar rootP)).dropLast ++ [MixSym.b1] := by
            rw [(jRes.2.2.2.2.2.2.1 hcond).2]
            simp only [hepa, ↓reduceIte]
            exact congrArg (· ++ [MixSym.b1]) hvP.2.2.2.2.2.2.2.2.2.2.1
          have h_drop_f :
              ([MixSym.f] ++
                repeatList ((applyH1 (G1.evalVar rootL)).tail.dropLast ++ [MixSym.b1]) (n + 1) ++
                ((applyH1 (G1.evalVar rootL)).tail.dropLast ++ [MixSym.a])).tail =
                repeatList ((applyH1 (G1.evalVar rootL)).tail.dropLast ++ [MixSym.b1]) (n + 1) ++
                  ((applyH1 (G1.evalVar rootL)).tail.dropLast ++ [MixSym.a]) := by
            simp only [List.cons_append, List.nil_append, List.tail_cons]
          rw [huM, applyH1_append_merge _ _ hap hrep_f, hB, h_drop_f,
            evalMix_append, evalMix_append, evalMix_append, evalMix_repeat]
          simp only [List.append_assoc, evalMix_append]
        · have hnap : Not ((G1.evalVar rootP).getLast? = some .a) := fun h => hepa (hvP.2.2.2.2.2.1.mpr h)
          have huM : OptVar.eval Gm uMix = applyH1 (G1.evalVar rootP) := by
            rw [(jRes.2.2.2.2.2.2.1 hcond).2]
            simp only [hepa, Bool.false_eq_true, ↓reduceIte]
            exact hvP.2.2.2.2.2.2.2.2.1
          rw [huM, applyH1_append_no_merge _ _ (fun h => hnap h.1), hB,
            evalMix_append, evalMix_append, evalMix_append, evalMix_repeat]
          simp only [evalMix, mixSymToBool, List.nil_append, List.append_assoc, evalMix_append]
      rw [hu_pref_eq, boolList_getElem!_append_lt _ _ h_pref_len, hrhs_pref]
    · have hna : Not ((G1.evalVar rootL).getLast? = some .a) := fun h => hea (hvL.2.2.2.2.2.1.mpr h)
      have hcond : (el.startsF && !el.endsA) = true := by
        cases hs : el.startsF <;> simp [hs] at hsf; simp [hea]
      have hvM : OptVar.eval Gm vMix = applyH1 (G1.evalVar rootL) := by
        rw [(jRes.2.2.2.2.2.2.2 hcond).1, hvL.2.2.2.2.2.2.2.2.1]
      have hv_ne_l : G1.evalVar rootL ≠ [] := by
        cases h : G1.evalVar rootL <;> simp [h] at hfl ⊢
      by_cases hepa : ep.endsA
      · have hap : (G1.evalVar rootP).getLast? = some .a := hvP.2.2.2.2.2.1.mp hepa
        have huM : OptVar.eval Gm uMix =
            (applyH1 (G1.evalVar rootP)).dropLast ++ [MixSym.b1] ++ (applyH1 (G1.evalVar rootL)).tail := by
          rw [(jRes.2.2.2.2.2.2.2 hcond).2]
          simp only [hepa, ↓reduceIte]
          rw [hvP.2.2.2.2.2.2.2.2.2.2.1, hvL.2.2.2.2.2.2.2.2.2.1]
        have huv_na : Not ((G1.evalVar rootP ++ G1.evalVar rootL).getLast? = some .a) := by
          rw [List.getLast?_append_of_ne_nil _ hv_ne_l]
          exact hna
        have heq_C :
            compressHist (G1.evalVar rootP ++ repeatList (G1.evalVar rootL) (n + 2)) =
              ip.pref.eval ++ repeatList ip.loop.eval (n + 1) := by
          rw [hip_pref_eq, hip_loop_eq, huM, hvM, compressHist, show n + 2 = (n + 1) + 1 from rfl,
            ← cons_repeatList_eq, ← List.append_assoc,
            applyH1_append_no_merge _ _ (fun h => huv_na h.1),
            applyH1_append_merge _ _ hap hfl,
            applyH1_repeat_no_endA hna (n + 1)]
          simp only [evalMix_append, evalMix_repeat, List.append_assoc]
        rw [heq_C, hrhs_pref]
      · have hnap : Not ((G1.evalVar rootP).getLast? = some .a) := fun h => hepa (hvP.2.2.2.2.2.1.mpr h)
        have huM : OptVar.eval Gm uMix = applyH1 (G1.evalVar rootP) := by
          rw [(jRes.2.2.2.2.2.2.2 hcond).2]
          simp only [hepa, Bool.false_eq_true, ↓reduceIte]
          exact hvP.2.2.2.2.2.2.2.2.1
        have heq_C2 :
            compressHist (G1.evalVar rootP ++ repeatList (G1.evalVar rootL) (n + 2)) =
              ip.pref.eval ++ repeatList ip.loop.eval (n + 2) := by
          rw [hip_pref_eq, hip_loop_eq, huM, hvM, compressHist,
            applyH1_append_no_merge _ _ (fun h => hnap h.1),
            applyH1_repeat_no_endA hna (n + 2), evalMix_append, evalMix_repeat]
        rw [heq_C2]

/-! ## Section 2: Normal-Form UDPDA to Transcript SLPs (`Lemma 4` and `Theorem 1(1)`) -/

/-- Single-step transcript token emitted on entering state `q` of a `NormUDPDA`:
`.f` when `accept q`, followed by `.a` when `readsA q`. -/
def stateTok {Q Gamma : Type} (N : NormUDPDA Q Gamma) (q : Q) : List HistSym :=
  (if N.accept q then [HistSym.f] else []) ++ (if N.readsA q then [HistSym.a] else [])

private theorem countA_stateTok {Q Gamma : Type} (N : NormUDPDA Q Gamma) (q : Q) :
    countA (stateTok N q) = if N.readsA q then 1 else 0 := by
  cases ha : N.accept q <;> cases hr : N.readsA q <;> simp [stateTok, ha, hr, countA]

/-- `K`-step finite transcript produced by `N` starting from configuration `c`. -/
def normTranscript {Q Gamma : Type} (N : NormUDPDA Q Gamma)
    (c : Prod Q (List Gamma)) : Nat -> List HistSym
  | 0 => []
  | k + 1 => stateTok N c.1 ++ normTranscript N (N.step c) k

/-- Additivity of `normTranscript` across sequential steps. -/
theorem normTranscript_add {Q Gamma : Type} (N : NormUDPDA Q Gamma)
    (c : Prod Q (List Gamma)) (k1 k2 : Nat) :
    normTranscript N c (k1 + k2) = normTranscript N c k1 ++ normTranscript N (N.run c k1) k2 := by
  induction k1 generalizing c with
  | zero => simp [normTranscript, NormUDPDA.run]
  | succ k ih =>
    rw [Nat.succ_add, normTranscript, ih (N.step c), normTranscript,
      NormUDPDA.run, List.append_assoc]

/-- `NormUDPDA.step` preserves non-emptiness of the stack. -/
theorem normStep_ne_nil {Q Gamma : Type} (N : NormUDPDA Q Gamma)
    {c : Prod Q (List Gamma)} (hne : Ne c.2 []) : Ne (N.step c).2 [] := by
  unfold NormUDPDA.step
  cases N.kind c.1 with
  | internal => exact hne
  | push => simp
  | pop =>
    rcases List.exists_cons_of_ne_nil hne with ⟨g, rest, heq⟩
    rw [heq]
    cases rest <;> simp

/-- `NormUDPDA.run` preserves non-emptiness of the stack. -/
theorem normRun_ne_nil {Q Gamma : Type} (N : NormUDPDA Q Gamma)
    {c : Prod Q (List Gamma)} (hne : Ne c.2 []) (k : Nat) : Ne (N.run c k).2 [] := by
  induction k generalizing c with
  | zero => exact hne
  | succ k ih => exact ih (normStep_ne_nil N hne)

private theorem hasFAtCount_stateTok_iff {Q Gamma : Type} (N : NormUDPDA Q Gamma)
    (q : Q) (n : Nat) :
    HasFAtCount (stateTok N q) n <-> (n = 0 /\ N.accept q = true) := by
  cases ha : N.accept q <;> cases hr : N.readsA q <;>
    simp only [stateTok, ha, hr, HasFAtCount, Bool.false_eq_true, and_false, and_true, ↓reduceIte]
  · constructor
    · rintro ⟨u, v, heq, _⟩; cases u <;> simp at heq
    · intro h; cases h
  · constructor
    · rintro ⟨u, v, heq, _⟩
      cases u with
      | nil => simp at heq
      | cons _ us =>
        cases us with
        | nil => simp at heq
        | cons _ _ => have hlen := congrArg List.length heq; simp at hlen
    · intro h; cases h
  · constructor
    · rintro ⟨u, v, heq, hcu⟩
      cases u with
      | nil => simp [countA] at hcu; exact hcu.symm
      | cons _ us => have hlen := congrArg List.length heq; simp at hlen
    · rintro rfl; exact ⟨[], [], rfl, rfl⟩
  · constructor
    · rintro ⟨u, v, heq, hcu⟩
      cases u with
      | nil => simp [countA] at hcu; exact hcu.symm
      | cons _ us =>
        cases us with
        | nil => simp at heq
        | cons _ _ => have hlen := congrArg List.length heq; simp at hlen
    · rintro rfl; exact ⟨[], [HistSym.a], rfl, rfl⟩

/-- Exact correspondence between accepting configurations within the first `K` steps and
`HasFAtCount` over `normTranscript N c K`. -/
theorem normTranscript_hasFAtCount_iff {Q Gamma : Type} (N : NormUDPDA Q Gamma)
    (c : Prod Q (List Gamma)) (K n : Nat) :
    HasFAtCount (normTranscript N c K) n <->
      Exists (fun k : Nat => k < K /\ N.readCount c k = n /\ N.accept (N.run c k).1 = true) := by
  induction K generalizing c n with
  | zero =>
    constructor
    · rintro ⟨u, v, heq, _⟩; simp [normTranscript] at heq
    · rintro ⟨k, hk, _⟩; omega
  | succ k ih =>
    rw [normTranscript, hasFAtCount_append_iff, hasFAtCount_stateTok_iff, countA_stateTok]
    constructor
    · rintro (⟨hn0, hacc⟩ | ⟨hle, hrest⟩)
      · exact ⟨0, Nat.zero_lt_succ k, hn0.symm, hacc⟩
      · obtain ⟨j, hj, hrc, hacc⟩ := (ih (N.step c) (n - if N.readsA c.1 then 1 else 0)).mp hrest
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_, hacc⟩
        rw [NormUDPDA.readCount, hrc]
        omega
    · rintro ⟨j, hj, hrc, hacc⟩
      cases j with
      | zero => exact Or.inl ⟨by rw [← hrc]; rfl, hacc⟩
      | succ j' =>
        right
        rw [NormUDPDA.readCount] at hrc
        have hle : (if N.readsA c.1 then 1 else 0) <= n := by omega
        refine ⟨hle, (ih (N.step c) (n - if N.readsA c.1 then 1 else 0)).mpr ?_⟩
        exact ⟨j', Nat.lt_of_succ_lt_succ hj, by omega, hacc⟩

/-- Equivalence between `N.Accepts n` and an ultimately periodic transcript `(trPref, trLoop)`
matching `normTranscript N (N.start, [N.bot]) (P + m * L)` for all `m`. -/
theorem upTranscript_accepts_iff {Q Gamma : Type} (N : NormUDPDA Q Gamma)
    (trPref trLoop : List HistSym) (P L : Nat) (hL : 1 <= L)
    (htr : forall m : Nat, normTranscript N (N.start, [N.bot]) (P + m * L) = trPref ++ repeatList trLoop m)
    (n : Nat) :
    N.Accepts n <-> Exists (fun m : Nat => HasFAtCount (trPref ++ repeatList trLoop m) n) := by
  constructor
  · rintro ⟨k, hk, hacc⟩
    have hlt : k < P + (k + 1) * L := by
      have hmul : k + 1 <= (k + 1) * L := Nat.le_mul_of_pos_right (k + 1) hL
      omega
    refine ⟨k + 1, ?_⟩
    rw [← htr (k + 1), normTranscript_hasFAtCount_iff]
    exact ⟨k, hlt, hk, hacc⟩
  · rintro ⟨m, hm⟩
    rw [← htr m, normTranscript_hasFAtCount_iff] at hm
    rcases hm with ⟨k, _, hrc, hacc⟩
    exact ⟨k, hrc, hacc⟩

/-- Return-segment / horizontal-segment predicate: from any non-empty stack `stk`, `N` reaches
`(q', stk)` in `T` steps without altering or inspecting `stk` below the entry boundary, emitting
transcript `tr`. -/
def StackOpaqueRun {Q Gamma : Type} (N : NormUDPDA Q Gamma)
    (T : Nat) (q q' : Q) (tr : List HistSym) : Prop :=
  forall stk : List Gamma, Ne stk [] -> N.run (q, stk) T = (q', stk) /\ normTranscript N (q, stk) T = tr

/-- Zero-step stack-opaque run witness. -/
theorem stackOpaqueRun_zero {Q Gamma : Type} (N : NormUDPDA Q Gamma) (q : Q) :
    StackOpaqueRun N 0 q q [] :=
  fun _ _ => ⟨rfl, rfl⟩

/-- Single internal-step stack-opaque run witness. -/
theorem stackOpaqueRun_internal {Q Gamma : Type} (N : NormUDPDA Q Gamma) {q : Q}
    (hk : N.kind q = .internal) : StackOpaqueRun N 1 q (N.transInt q) (stateTok N q) := by
  intro stk _
  simp [NormUDPDA.run, NormUDPDA.step, normTranscript, hk]

/-- Sequential composition of stack-opaque runs. -/
theorem stackOpaqueRun_comp {Q Gamma : Type} {N : NormUDPDA Q Gamma}
    {T1 T2 : Nat} {q1 q2 q3 : Q} {tr1 tr2 : List HistSym}
    (h1 : StackOpaqueRun N T1 q1 q2 tr1) (h2 : StackOpaqueRun N T2 q2 q3 tr2) :
    StackOpaqueRun N (T1 + T2) q1 q3 (tr1 ++ tr2) := by
  intro stk hne
  obtain ⟨r1, t1⟩ := h1 stk hne
  obtain ⟨r2, t2⟩ := h2 stk hne
  constructor
  · rw [NormUDPDA.run_add, r1, r2]
  · rw [normTranscript_add, t1, r1, t2]

/-- Matched push/exit/pop stack-opaque run witness for `(R3)`. -/
theorem stackOpaqueRun_pushPop {Q Gamma : Type} {N : NormUDPDA Q Gamma}
    {q q'' : Q} {T2 : Nat} {trE : List HistSym}
    (hkPush : N.kind q = .push)
    (hExit : StackOpaqueRun N T2 (N.transPush q).1 q'' trE) (hkPop : N.kind q'' = .pop) :
    StackOpaqueRun N (1 + T2 + 1) q (N.transPop q'' (N.transPush q).2)
      (stateTok N q ++ trE ++ stateTok N q'') := by
  intro stk hne
  have hgne : Ne ((N.transPush q).2 :: stk) [] := List.cons_ne_nil _ stk
  have h1 : N.run (q, stk) 1 = ((N.transPush q).1, (N.transPush q).2 :: stk) := by
    simp only [NormUDPDA.run, NormUDPDA.step, hkPush]
  have ht1 : normTranscript N (q, stk) 1 = stateTok N q := by
    simp only [normTranscript, List.append_nil]
  obtain ⟨h2, ht2⟩ := hExit ((N.transPush q).2 :: stk) hgne
  have h3 : N.step (q'', (N.transPush q).2 :: stk) = (N.transPop q'' (N.transPush q).2, stk) := by
    rcases List.exists_cons_of_ne_nil hne with ⟨g2, rest, heq⟩
    subst heq
    simp only [NormUDPDA.step, hkPop]
  have ht3 : normTranscript N (q'', (N.transPush q).2 :: stk) 1 = stateTok N q'' := by
    simp only [normTranscript, List.append_nil]
  constructor
  · rw [NormUDPDA.run_add, NormUDPDA.run_add, h1, h2]
    simp only [NormUDPDA.run, h3]
  · rw [normTranscript_add, normTranscript_add, NormUDPDA.run_add, ht1, h1, ht2, h2, ht3,
      List.append_assoc]

/-- One active step along `fG` (`dom H` or `dom W`): takes `>= 1` moves from `(q, stk)` (`stk ≠ []`)
to `(q', stk')` with `stk' ≠ []` and deterministic transcript `tr`. -/
def EdgeRun {Q Gamma : Type} (N : NormUDPDA Q Gamma) (q q' : Q) (tr : List HistSym) : Prop :=
  Exists (fun T : Nat => 1 <= T /\
    forall stk : List Gamma, Ne stk [] ->
      Ne (N.run (q, stk) T).2 [] /\ (N.run (q, stk) T).1 = q' /\ normTranscript N (q, stk) T = tr)

/-- Sequential composition of `EdgeRun` witnesses. -/
theorem edgeRun_comp {Q Gamma : Type} {N : NormUDPDA Q Gamma} {q1 q2 q3 : Q}
    {tr1 tr2 : List HistSym} (h1 : EdgeRun N q1 q2 tr1) (h2 : EdgeRun N q2 q3 tr2) :
    EdgeRun N q1 q3 (tr1 ++ tr2) := by
  rcases h1 with ⟨T1, hT1, r1⟩
  rcases h2 with ⟨T2, hT2, r2⟩
  refine ⟨T1 + T2, Nat.le_add_right_of_le hT1, fun stk hne => ?_⟩
  obtain ⟨hne1, hq1, ht1⟩ := r1 stk hne
  have hcfg : N.run (q1, stk) T1 = (q2, (N.run (q1, stk) T1).2) := by
    exact Prod.ext hq1 rfl
  obtain ⟨hne2, hq2, ht2⟩ := r2 (N.run (q1, stk) T1).2 hne1
  refine ⟨?_, ?_, ?_⟩
  · rw [NormUDPDA.run_add, hcfg]; exact hne2
  · rw [NormUDPDA.run_add, hcfg]; exact hq2
  · rw [normTranscript_add, ht1, hcfg, ht2]

/-- Iterated cycle `EdgeRun` witness for `(R4)`. -/
theorem edgeRun_iter {Q Gamma : Type} {N : NormUDPDA Q Gamma} {q0 : Q} {tr : List HistSym}
    (h : EdgeRun N q0 q0 tr) :
    Exists (fun L : Nat => 1 <= L /\ forall (stk : List Gamma) (m : Nat), Ne stk [] ->
      Ne (N.run (q0, stk) (m * L)).2 [] /\ (N.run (q0, stk) (m * L)).1 = q0 /\
      normTranscript N (q0, stk) (m * L) = repeatList tr m) := by
  rcases h with ⟨L, hL, hr⟩
  refine ⟨L, hL, fun stk m hne => ?_⟩
  induction m generalizing stk with
  | zero =>
    simp only [Nat.zero_mul]
    exact ⟨hne, rfl, rfl⟩
  | succ k ih =>
    rw [Nat.succ_mul, NormUDPDA.run_add, normTranscript_add, repeatList]
    obtain ⟨hnek, hqk, htk⟩ := ih stk hne
    have hcfg : N.run (q0, stk) (k * L) = (q0, (N.run (q0, stk) (k * L)).2) := Prod.ext hqk rfl
    obtain ⟨hnex, hqx, htx⟩ := hr (N.run (q0, stk) (k * L)).2 hnek
    rw [hcfg, htk]
    exact ⟨hnex, hqx, congrArg (repeatList tr k ++ ·) htx⟩

/-- Non-returning infinite computation invariant from state `q`: for every non-empty stack `stk`,
after `P + m * L` steps (`1 <= L`), `N` emits `trPref ++ repeatList trLoop m`. -/
def NonRetTrans {Q Gamma : Type} (N : NormUDPDA Q Gamma)
    (q : Q) (trPref trLoop : List HistSym) : Prop :=
  Exists (fun P : Nat => Exists (fun L : Nat => 1 <= L /\
    forall (stk : List Gamma) (m : Nat), Ne stk [] ->
      normTranscript N (q, stk) (P + m * L) = trPref ++ repeatList trLoop m))

/-- Prepending an `EdgeRun` preserves `NonRetTrans`. -/
theorem nonRetTrans_of_edge {Q Gamma : Type} {N : NormUDPDA Q Gamma} {q q' : Q}
    {trE trPref trLoop : List HistSym}
    (he : EdgeRun N q q' trE) (hnr : NonRetTrans N q' trPref trLoop) :
    NonRetTrans N q (trE ++ trPref) trLoop := by
  rcases he with ⟨T, _, hrun⟩
  rcases hnr with ⟨P, L, hL, htr⟩
  refine ⟨T + P, L, hL, fun stk m hne => ?_⟩
  obtain ⟨hne1, hq1, ht1⟩ := hrun stk hne
  have hcfg : N.run (q, stk) T = (q', (N.run (q, stk) T).2) := Prod.ext hq1 rfl
  rw [Nat.add_assoc, normTranscript_add, ht1, hcfg, htr _ m hne1, List.append_assoc]

/-- Pre-seeded initial transcript SLP over `HistSym`: `0 |-> [.f]`, `1 |-> [.a]`, `2 |-> [.f, .a]`. -/
def dpInitSLP : SLP HistSym :=
  (SLP.pushConcat (SLP.pushTerm (SLP.pushTerm (SLP.empty HistSym) HistSym.f).1 HistSym.a).1
    0 1 (by decide) (by decide)).1

/-- Specification for `dpInitSLP`. -/
theorem dpInitSLP_spec :
    dpInitSLP.size = 3 /\
    dpInitSLP.evalVar 0 = [HistSym.f] /\
    dpInitSLP.evalVar 1 = [HistSym.a] /\
    dpInitSLP.evalVar 2 = [HistSym.f, HistSym.a] := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- `OptVar` encoding `stateTok N q` using only the 3 shared nodes of `dpInitSLP`. -/
def stateTokVar {Q Gamma : Type} (N : NormUDPDA Q Gamma) (q : Q) : OptVar :=
  match N.accept q, N.readsA q with
  | false, false => none
  | true, false => some 0
  | false, true => some 1
  | true, true => some 2

/-- Correctness of `stateTokVar` on any extension of `dpInitSLP`. -/
theorem stateTokVar_spec {Q Gamma : Type} (N : NormUDPDA Q Gamma) (q : Q)
    {slp : SLP HistSym} (hext : dpInitSLP.Extends slp) :
    OptVar.Valid slp (stateTokVar N q) /\ OptVar.eval slp (stateTokVar N q) = stateTok N q := by
  have hsz : dpInitSLP.size = 3 := dpInitSLP_spec.1
  have hslp := hext.size_le
  cases ha : N.accept q <;> cases hr : N.readsA q
  · simp [stateTokVar, stateTok, ha, hr, OptVar.eval]
    trivial
  · refine ⟨by simp only [stateTokVar, ha, hr, OptVar.Valid]; omega, ?_⟩
    simp only [stateTokVar, stateTok, ha, hr, OptVar.eval]
    exact (hext.evalVar_eq (by rw [hsz]; decide)).trans dpInitSLP_spec.2.2.1
  · refine ⟨by simp only [stateTokVar, ha, hr, OptVar.Valid]; omega, ?_⟩
    simp only [stateTokVar, stateTok, ha, hr, OptVar.eval]
    exact (hext.evalVar_eq (by rw [hsz]; decide)).trans dpInitSLP_spec.2.1
  · refine ⟨by simp only [stateTokVar, ha, hr, OptVar.Valid]; omega, ?_⟩
    simp only [stateTokVar, stateTok, ha, hr, OptVar.eval]
    exact (hext.evalVar_eq (by rw [hsz]; decide)).trans dpInitSLP_spec.2.2.2

/-- Partitioned DP status `(I1)` for each control state `q : Fin n`:
`dom E |_| dom H |_| dom W |_| NonRet`. -/
inductive DPStatus (n : Nat) where
  | exit (target : Fin n) (expr : OptVar)
  | horiz (target : Fin n) (expr : OptVar)
  | push
  | nonret (pref loop : OptVar)
  deriving DecidableEq

/-- Combined invariants `(I2)`-`(I5)` for `DPStatus n` at state `q : Fin n`. -/
def DPStatus.Valid {Gamma : Type} {n : Nat} (N : NormUDPDA (Fin n) Gamma)
    (slp : SLP HistSym) (q : Fin n) : DPStatus n -> Prop
  | .exit target expr =>
    OptVar.Valid slp expr /\ N.kind target = .pop /\
    Exists (fun T : Nat => StackOpaqueRun N T q target (OptVar.eval slp expr))
  | .horiz target expr =>
    OptVar.Valid slp expr /\
    Exists (fun T : Nat => 1 <= T /\ StackOpaqueRun N T q target (OptVar.eval slp expr))
  | .push =>
    N.kind q = .push
  | .nonret pref loop =>
    OptVar.Valid slp pref /\ OptVar.Valid slp loop /\
    NonRetTrans N q (OptVar.eval slp pref) (OptVar.eval slp loop)

/-- `DPStatus.Valid` is preserved along `SLP.Extends`. -/
theorem dpStatus_valid_extends {Gamma : Type} {n : Nat} {N : NormUDPDA (Fin n) Gamma}
    {slp1 slp2 : SLP HistSym} (hext : slp1.Extends slp2) {q : Fin n} {s : DPStatus n}
    (hs : DPStatus.Valid N slp1 q s) : DPStatus.Valid N slp2 q s := by
  cases s with
  | exit target expr =>
    exact ⟨hs.1.extends hext, hs.2.1, by rw [OptVar.Extends.eval_eq hext hs.1]; exact hs.2.2⟩
  | horiz target expr =>
    exact ⟨hs.1.extends hext, by rw [OptVar.Extends.eval_eq hext hs.1]; exact hs.2⟩
  | push => exact hs
  | nonret pref loop =>
    refine ⟨hs.1.extends hext, hs.2.1.extends hext, ?_⟩
    rw [OptVar.Extends.eval_eq hext hs.1, OptVar.Extends.eval_eq hext hs.2.1]
    exact hs.2.2

/-- Potential weight per state: `2` for `.push` (`dom W`), `1` for `.horiz` (`dom H`), `0` otherwise. -/
def dpWeight {n : Nat} : DPStatus n -> Nat
  | .push => 2
  | .horiz _ _ => 1
  | .exit _ _ => 0
  | .nonret _ _ => 0

/-- Auxiliary partial sum over `0..k-1` on `Fin n`. -/
def sumFinAux (n : Nat) (f : Fin n -> Nat) : Nat -> Nat
  | 0 => 0
  | k + 1 => sumFinAux n f k + if h : k < n then f ⟨k, h⟩ else 0

/-- Total sum over `Fin n`. -/
def sumFin (n : Nat) (f : Fin n -> Nat) : Nat :=
  sumFinAux n f n

/-- Uniform upper bound on `sumFinAux`. -/
theorem sumFinAux_le (n : Nat) (f : Fin n -> Nat) (C : Nat)
    (hle : forall q : Fin n, f q <= C) : forall k : Nat, sumFinAux n f k <= k * C
  | 0 => by simp [sumFinAux]
  | k + 1 => by
    have ih := sumFinAux_le n f C hle k
    rw [sumFinAux, Nat.succ_mul]
    by_cases hkn : k < n
    · have h1 := hle ⟨k, hkn⟩
      simp only [hkn, ↓reduceDIte]
      omega
    · simp only [hkn, ↓reduceDIte]
      omega

/-- Pointwise decrease lemma for `sumFinAux`. -/
theorem sumFinAux_update_drop (n : Nat) (q : Fin n) (f g : Fin n -> Nat) (d : Nat)
    (hother : forall q' : Fin n, Ne q' q -> g q' = f q')
    (hdrop : g q + d <= f q) :
    forall k : Nat, (q.1 < k -> sumFinAux n g k + d <= sumFinAux n f k) /\
      (k <= q.1 -> sumFinAux n g k = sumFinAux n f k)
  | 0 => ⟨fun h => by omega, fun _ => rfl⟩
  | k + 1 => by
    have ih := sumFinAux_update_drop n q f g d hother hdrop k
    constructor
    · intro hlt
      rw [sumFinAux, sumFinAux]
      by_cases hqk : q.1 = k
      · have hkn : k < n := hqk ▸ q.2
        have hqeq : (⟨k, hkn⟩ : Fin n) = q := Fin.ext hqk.symm
        have heq_prev := ih.2 (Nat.le_of_eq hqk.symm)
        simp only [hkn, ↓reduceDIte, hqeq, heq_prev]
        omega
      · have hlt' : q.1 < k := by omega
        have hle' := ih.1 hlt'
        by_cases hkn : k < n
        · have hne : Ne (⟨k, hkn⟩ : Fin n) q := fun h => hqk (congrArg Fin.val h).symm
          simp only [hkn, ↓reduceDIte, hother _ hne]
          omega
        · simp only [hkn, ↓reduceDIte]
          omega
    · intro hle
      rw [sumFinAux, sumFinAux]
      have hle' : k <= q.1 := by omega
      have heq_prev := ih.2 hle'
      by_cases hkn : k < n
      · have hne : Ne (⟨k, hkn⟩ : Fin n) q := fun h => by
          have : k = q.1 := congrArg Fin.val h
          omega
        simp only [hkn, ↓reduceDIte, hother _ hne, heq_prev]
      · simp only [hkn, ↓reduceDIte, heq_prev]

/-- Potential function `Phi(status) = sum_q dpWeight(status q) <= 2 * n`. -/
def dpPhi {n : Nat} (status : Fin n -> DPStatus n) : Nat :=
  sumFin n (fun q => dpWeight (status q))

/-- Potential upper bound `dpPhi <= 2 * n`. -/
theorem dpPhi_le_two_mul {n : Nat} (status : Fin n -> DPStatus n) :
    dpPhi status <= 2 * n := by
  have h := sumFinAux_le n (fun q => dpWeight (status q)) 2 (fun q => by
    cases status q <;> simp [dpWeight]) n
  change sumFinAux n (fun q => dpWeight (status q)) n <= 2 * n
  omega

/-- Single-entry potential decrease lemma for `dpPhi`. -/
theorem dpPhi_update_drop {n : Nat} (s1 s2 : Fin n -> DPStatus n) (q : Fin n) (d : Nat)
    (hother : forall q' : Fin n, Ne q' q -> s2 q' = s1 q')
    (hdrop : dpWeight (s2 q) + d <= dpWeight (s1 q)) :
    dpPhi s2 + d <= dpPhi s1 :=
  (sumFinAux_update_drop n q (fun x => dpWeight (s1 x)) (fun x => dpWeight (s2 x)) d
    (fun q' h => congrArg dpWeight (hother q' h)) hdrop n).1 q.2

/-- Invariant-carrying DP state for `Lemma 4`. -/
structure DPState (n : Nat) {Gamma : Type} (N : NormUDPDA (Fin n) Gamma) where
  -- Current straight-line program over `HistSym`.
  slp : SLP HistSym
  -- Current partition status for each control state `q`.
  status : Fin n -> DPStatus n
  -- Extension witness from `dpInitSLP`.
  extInit : dpInitSLP.Extends slp
  -- Size potential bound `slp.size + 2 * dpPhi status <= 4 * n + 3`.
  bound : slp.size + 2 * dpPhi status <= 4 * n + 3
  -- All entries in `status` satisfy invariants `(I2)`-`(I5)`.
  valid : forall q : Fin n, DPStatus.Valid N slp q (status q)

/-- Initialization stage of `Lemma 4`: sets `E(q) = q` for `pop`, `H(q) = transInt q` for
`internal`, `W(q) = transPush q` for `push`, and `NonRet = empty`. -/
def dpInitState {n : Nat} {Gamma : Type} (N : NormUDPDA (Fin n) Gamma) : DPState n N where
  slp := dpInitSLP
  status := fun q =>
    match N.kind q with
    | .pop => .exit q none
    | .internal => .horiz (N.transInt q) (stateTokVar N q)
    | .push => .push
  extInit := SLP.Extends.refl dpInitSLP
  bound := by
    have hphi := dpPhi_le_two_mul (n := n) (fun q =>
      match N.kind q with
      | .pop => .exit q none
      | .internal => .horiz (N.transInt q) (stateTokVar N q)
      | .push => .push)
    have hsz : dpInitSLP.size = 3 := dpInitSLP_spec.1
    omega
  valid := fun q => by
    cases hk : N.kind q with
    | internal =>
      have hst := stateTokVar_spec N q (SLP.Extends.refl dpInitSLP)
      exact ⟨hst.1, ⟨1, Nat.le_refl 1, by rw [hst.2]; exact stackOpaqueRun_internal N hk⟩⟩
    | push =>
      exact hk
    | pop =>
      exact ⟨trivial, hk, ⟨0, by simp [OptVar.eval]; exact stackOpaqueRun_zero N q⟩⟩
