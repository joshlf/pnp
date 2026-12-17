/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import PNP.KruckmanRSZ12AdviceAutomataCore

/-!
# Strict Advice-Alphabet Hierarchy via Mealy Transducer Diagonalization (`PNP.KruckmanRSZ12AdviceHierarchyTheorem`)

This module formalizes Section 3 (*On the role of alphabet size*) of Alex Kruckman, Sasha
Rubin, John Sheridan, and Ben Zax, *"A Myhill-Nerode theorem for automata with advice"*
(GandALF 2012, EPTCS Vol. 96, pp. 238–246, `doi:10.4204/EPTCS.96.18`, `arXiv:1210.2462v1`):

1. **Prefix Language `prefLang A`:**
   - Defines `prefLang A : List α → Bool` and proves every infinite stream `A : ℕ → Fin (k + 1)`
     has `REGA (k + 1) (prefLang A)` via a 2-state `AdviceAutomaton`.
2. **Standalone Deterministic Infinite-Word Mealy Transducer (`MealyTransducer`) and `M ↦ M*`:**
   - Models deterministic length-preserving infinite-word transducers `Q × Γ → Q × α` directly,
     independent of finite-word nondeterministic block transducers.
   - Reduces any `AdviceAutomaton` recognizing `prefLang A` with `k`-letter advice `B` to a
     deterministic `MealyTransducer` `automatonToTransducer` restricted to the accepting states
     `{q : Q // M.accept q = true}` (avoiding undefined transitions on rejecting states `Q \ F`),
     proving `M*[B] = A`.
3. **Pure-`ℕ` Pigeonhole Shrinking & Proposition 5 (`REGA k ⊊ REGA (k + 1)`):**
   - Proves that for any `S : Finset Q` (`S.Nonempty`) and transducer `Fin k → Fin (k + 1)`,
     some output letter `a : Fin (k + 1)` shrinks the reachable next-state set strictly with
     `(k + 1) * |S'| ≤ k * |S|` (pure-`ℕ` arithmetic without rationals or reals).
   - Iterates shrinking to construct a finite forbidden factor `buildForbiddenFactor M S` never
     emitted by `M`, enumerates all finite-state transducers explicitly via `decodePos`, and
     concatenates their forbidden factors into `diagWord k`.
   - Proves **Proposition 5** (`proposition5_diagonal_transducer`,
     `proposition5_rega_strict_hierarchy`): `REGA k ⊊ REGA (k + 1)` for every `k ≥ 1`,
     alongside the `k = 0` boundary `REGA 0 = ∅ ⊊ REGA 1` (`rega_zero_ssubset_one`).
-/

set_option autoImplicit false

namespace PNP.KruckmanRSZ12AdviceHierarchyTheorem

open PNP.KruckmanRSZ12AdviceAutomataCore

/-! ## Section 1: Prefix Languages and 2-State Upper Bound -/

/-- Auxiliary prefix predicate checking whether `w` matches `A` starting at offset `i`. -/
def prefAux {α : Type} [DecidableEq α] (A : ℕ → α) : ℕ → List α → Bool
  | _, [] => true
  | i, a :: w => decide (a = A i) && prefAux A (i + 1) w

/-- Language `Pref(A)` of all finite initial segments of an infinite stream `A : ℕ → α`. -/
def prefLang {α : Type} [DecidableEq α] (A : ℕ → α) (w : List α) : Bool :=
  prefAux A 0 w

/-- `prefAux` on `[]` is `true`. -/
@[simp] theorem prefAux_nil {α : Type} [DecidableEq α] (A : ℕ → α) (i : ℕ) :
    prefAux A i [] = true := rfl

/-- `prefAux` on `a :: w` checks `a = A i` and recurses at `i + 1`. -/
@[simp] theorem prefAux_cons {α : Type} [DecidableEq α] (A : ℕ → α) (i : ℕ)
    (a : α) (w : List α) :
    prefAux A i (a :: w) = (decide (a = A i) && prefAux A (i + 1) w) := rfl

/-- `prefAux` distributes over list concatenation by shifting the offset by `u.length`. -/
theorem prefAux_append {α : Type} [DecidableEq α] (A : ℕ → α) (i : ℕ) (u v : List α) :
    prefAux A i (u ++ v) = (prefAux A i u && prefAux A (i + u.length) v) := by
  induction u generalizing i with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, prefAux_cons, List.length_cons, ih (i + 1), Bool.and_assoc]
      rw [show i + 1 + u.length = i + (u.length + 1) by omega]

/-- Appending one character `a` to `u` tests `prefLang A u` and `a = A u.length`. -/
theorem prefLang_snoc {α : Type} [DecidableEq α] (A : ℕ → α) (u : List α) (a : α) :
    prefLang A (u ++ [a]) = (prefLang A u && decide (a = A u.length)) := by
  dsimp only [prefLang]
  rw [prefAux_append, Nat.zero_add]
  simp

/-- Every canonical finite prefix `List.ofFn (fun i : Fin n => A i.val)` belongs to
`prefLang A`. -/
theorem prefLang_prefix {α : Type} [DecidableEq α] (A : ℕ → α) (n : ℕ) :
    prefLang A (List.ofFn (fun i : Fin n => A i.val)) = true := by
  suffices h : ∀ (k len : ℕ),
      prefAux A k (List.ofFn (fun i : Fin len => A (k + i.val))) = true by
    simpa only [prefLang, Nat.zero_add] using h 0 n
  intro k len
  induction len generalizing k with
  | zero => simp
  | succ len ih =>
      rw [List.ofFn_succ]
      simp only [Fin.val_zero, Nat.add_zero, Fin.val_succ, prefAux_cons, decide_true,
        Bool.true_and]
      have hfn : (fun i : Fin len => A (k + (i.val + 1))) =
          (fun i : Fin len => A (k + 1 + i.val)) := by
        funext i
        congr 1
        omega
      rw [hfn]
      exact ih (k + 1)

/-- Every prefix language `prefLang A` for `A : ℕ → Fin (k + 1)` lies in `REGA (k + 1)` via
a 2-state `AdviceAutomaton`. -/
theorem prefLang_rega {k : ℕ} (A : ℕ → Fin (k + 1)) :
    REGA (k + 1) (prefLang A) := by
  let M : AdviceAutomaton (Fin (k + 1)) (Fin (k + 1)) Bool :=
    { start := true
      step := fun ok b a => ok && decide (a = b)
      accept := id }
  refine ⟨A, Bool, inferInstance, M, ?_⟩
  funext w
  dsimp only [AdviceAutomaton.lang, AdviceAutomaton.eval, AdviceAutomaton.run]
  have hrun : ∀ (i : ℕ) (ok : Bool) (u : List (Fin (k + 1))),
      M.runFrom A i ok u = (ok && prefAux A i u) := by
    intro i ok u
    induction u generalizing i ok with
    | nil => simp
    | cons a u ih =>
        rw [AdviceAutomaton.runFrom_cons, ih (i + 1) (M.step ok (A i) a)]
        simp [M, prefAux_cons, Bool.and_assoc]
  rw [hrun 0 true w]
  simp [M, prefLang]

/-! ## Section 2: Deterministic Mealy Transducers and Reduction `M ↦ M*` -/

/-- A deterministic length-preserving infinite-word Mealy transducer reading an advice
stream over `Γ` and emitting one character in `α` per step. -/
structure MealyTransducer (Γ α Q : Type) where
  -- Initial state.
  start : Q
  -- Next-state transition function.
  step : Q → Γ → Q
  -- Per-step output symbol function.
  out : Q → Γ → α

namespace MealyTransducer

/-- State of `M` after reading the first `n` characters of `B : ℕ → Γ`. -/
def runState {Γ α Q : Type} (M : MealyTransducer Γ α Q) (B : ℕ → Γ) : ℕ → Q
  | 0 => M.start
  | n + 1 => M.step (M.runState B n) (B n)

/-- Infinite output stream `M[B]` produced by `M` on infinite input `B`. -/
def output {Γ α Q : Type} (M : MealyTransducer Γ α Q) (B : ℕ → Γ) (n : ℕ) : α :=
  M.out (M.runState B n) (B n)

/-- Re-indexes the state space of a `MealyTransducer` along an equivalence `e : Q ≃ Q'`. -/
def mapEquiv {Γ α Q Q' : Type} (e : Q ≃ Q') (M : MealyTransducer Γ α Q) :
    MealyTransducer Γ α Q' where
  start := e M.start
  step q' b := e (M.step (e.symm q') b)
  out q' b := M.out (e.symm q') b

/-- `mapEquiv` commutes with `runState`. -/
theorem mapEquiv_runState {Γ α Q Q' : Type} (e : Q ≃ Q') (M : MealyTransducer Γ α Q)
    (B : ℕ → Γ) (n : ℕ) :
    (M.mapEquiv e).runState B n = e (M.runState B n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      dsimp only [runState]
      rw [ih]
      dsimp only [mapEquiv]
      rw [Equiv.symm_apply_apply]

/-- `mapEquiv` preserves the infinite output stream `output B` identically. -/
theorem mapEquiv_output {Γ α Q Q' : Type} (e : Q ≃ Q') (M : MealyTransducer Γ α Q)
    (B : ℕ → Γ) : (M.mapEquiv e).output B = M.output B := by
  funext n
  dsimp only [output]
  rw [mapEquiv_runState]
  dsimp only [mapEquiv]
  rw [Equiv.symm_apply_apply]

end MealyTransducer

/-- Accepting-state subtype `{q : Q // M.accept q = true}` used as the state space of `M*`,
restricting transitions to accepting states rather than undefined `Q \ F` states. -/
abbrev AccState {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) : Type :=
  { q : Q // M.accept q = true }

/-- Constructs the deterministic Mealy transducer `M*` on `AccState M` from any advice
automaton `M` whose start state is accepting. -/
noncomputable def automatonToTransducer {k : ℕ} {Q : Type}
    (M : AdviceAutomaton (Fin (k + 1)) (Fin k) Q)
    (hstart : M.accept M.start = true) :
    MealyTransducer (Fin k) (Fin (k + 1)) (AccState M) :=
  letI := Classical.propDecidable
  { start := ⟨M.start, hstart⟩
    step := fun q b =>
      if h : ∃ a : Fin (k + 1), M.accept (M.step q.1 b a) = true then
        ⟨M.step q.1 b (Classical.choose h), Classical.choose_spec h⟩
      else
        ⟨M.start, hstart⟩
    out := fun q b =>
      if h : ∃ a : Fin (k + 1), M.accept (M.step q.1 b a) = true then
        Classical.choose h
      else
        0 }

/-- **Reduction `M ↦ M*` (`M*[B] = A`):**
Whenever an `AdviceAutomaton` `M` recognizes `prefLang A` using `Fin k`-advice `B`, the
accepting-state transducer `automatonToTransducer M` produces `A` on input `B`. -/
theorem automatonToTransducer_output {k : ℕ} {Q : Type}
    (M : AdviceAutomaton (Fin (k + 1)) (Fin k) Q)
    {A : ℕ → Fin (k + 1)} {B : ℕ → Fin k} (hM : M.lang B = prefLang A) :
    ∃ hstart : M.accept M.start = true,
      (automatonToTransducer M hstart).output B = A := by
  classical
  have hstart : M.accept M.start = true := by
    have h0 := congrFun hM []
    simpa only [AdviceAutomaton.lang, AdviceAutomaton.eval, AdviceAutomaton.run_nil,
      prefLang, prefAux_nil] using h0
  refine ⟨hstart, ?_⟩
  let prefW : ℕ → List (Fin (k + 1)) := fun n => List.ofFn (fun i : Fin n => A i.val)
  have hprefW_len : ∀ n : ℕ, (prefW n).length = n := fun n => by simp [prefW]
  have hprefW_acc : ∀ n : ℕ, M.accept (M.run B (prefW n)) = true := fun n => by
    have hn := congrFun hM (prefW n)
    change M.accept (M.run B (prefW n)) = prefLang A (prefW n) at hn
    rw [hn]
    exact prefLang_prefix A n
  have hprefW_snoc : ∀ n : ℕ, prefW (n + 1) = prefW n ++ [A n] := fun n => by
    apply List.ext_getElem
    · simp [prefW]
    · intro i h1 h2
      simp only [prefW, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
        List.getElem_singleton]
      split_ifs with hlt
      · rfl
      · have hi : i = n := by
          simp only [prefW, List.length_ofFn] at h1
          omega
        subst hi
        rfl
  have hstate : ∀ n : ℕ,
      (automatonToTransducer M hstart).runState B n =
        ⟨M.run B (prefW n), hprefW_acc n⟩ := by
    intro n
    induction n with
    | zero =>
        apply Subtype.ext
        rfl
    | succ n ih =>
        dsimp only [MealyTransducer.runState]
        rw [ih]
        have hex : ∃ a : Fin (k + 1),
            M.accept (M.step (M.run B (prefW n)) (B n) a) = true := by
          refine ⟨A n, ?_⟩
          have hsnoc : M.step (M.run B (prefW n)) (B n) (A n) =
              M.run B (prefW (n + 1)) := by
            rw [hprefW_snoc, M.run_snoc, hprefW_len]
          rw [hsnoc]
          exact hprefW_acc (n + 1)
        have huniq : ∀ a : Fin (k + 1),
            M.accept (M.step (M.run B (prefW n)) (B n) a) = true → a = A n := by
          intro a ha
          have hrun_a : M.step (M.run B (prefW n)) (B n) a =
              M.run B (prefW n ++ [a]) := by
            rw [M.run_snoc, hprefW_len]
          rw [hrun_a] at ha
          have hlang := congrFun hM (prefW n ++ [a])
          change M.accept (M.run B (prefW n ++ [a])) =
            prefLang A (prefW n ++ [a]) at hlang
          rw [ha] at hlang
          have hsn := hlang.symm
          rw [prefLang_snoc, hprefW_len, prefLang_prefix, Bool.true_and] at hsn
          exact of_decide_eq_true hsn
        have hch : Classical.choose hex = A n := huniq _ (Classical.choose_spec hex)
        dsimp only [automatonToTransducer]
        simp only [hex, ↓reduceDIte]
        apply Subtype.ext
        dsimp only
        rw [hch, hprefW_snoc, M.run_snoc, hprefW_len]
  funext n
  dsimp only [MealyTransducer.output]
  rw [hstate n]
  have hex : ∃ a : Fin (k + 1),
      M.accept (M.step (M.run B (prefW n)) (B n) a) = true := by
    refine ⟨A n, ?_⟩
    have hsnoc : M.step (M.run B (prefW n)) (B n) (A n) = M.run B (prefW (n + 1)) := by
      rw [hprefW_snoc, M.run_snoc, hprefW_len]
    rw [hsnoc]
    exact hprefW_acc (n + 1)
  have huniq : ∀ a : Fin (k + 1),
      M.accept (M.step (M.run B (prefW n)) (B n) a) = true → a = A n := by
    intro a ha
    have hrun_a : M.step (M.run B (prefW n)) (B n) a = M.run B (prefW n ++ [a]) := by
      rw [M.run_snoc, hprefW_len]
    rw [hrun_a] at ha
    have hlang := congrFun hM (prefW n ++ [a])
    change M.accept (M.run B (prefW n ++ [a])) = prefLang A (prefW n ++ [a]) at hlang
    rw [ha] at hlang
    have hsn := hlang.symm
    rw [prefLang_snoc, hprefW_len, prefLang_prefix, Bool.true_and] at hsn
    exact of_decide_eq_true hsn
  dsimp only [automatonToTransducer]
  simp only [hex, ↓reduceDIte]
  exact huniq _ (Classical.choose_spec hex)

/-! ## Section 3: Pure-`ℕ` Pigeonhole Shrinking and Forbidden Factors -/

/-- Reachable next-state subset `S'` from `S` on output symbol `a : Fin (k + 1)`. -/
def nextSet {k : ℕ} {Q : Type} [DecidableEq Q]
    (M : MealyTransducer (Fin k) (Fin (k + 1)) Q) (S : Finset Q) (a : Fin (k + 1)) :
    Finset Q :=
  ((S ×ˢ (Finset.univ : Finset (Fin k))).filter (fun p => M.out p.1 p.2 = a)).image
    (fun p => M.step p.1 p.2)

private theorem exists_min_fin {m : ℕ} (hm : 0 < m) (f : Fin m → ℕ) :
    ∃ i₀ : Fin m, ∀ i : Fin m, f i₀ ≤ f i := by
  induction m with
  | zero => exact absurd hm (Nat.lt_irrefl 0)
  | succ m ih =>
      cases m with
      | zero =>
          exact ⟨0, fun i => by rw [Fin.eq_zero i]⟩
      | succ m' =>
          obtain ⟨j₀, hj₀⟩ := ih (Nat.succ_pos m') (fun j => f j.castSucc)
          by_cases hle : f j₀.castSucc ≤ f (Fin.last (m' + 1))
          · refine ⟨j₀.castSucc, fun i => ?_⟩
            by_cases hlast : i.val = m' + 1
            · have hi : i = Fin.last (m' + 1) := Fin.ext hlast
              rw [hi]
              exact hle
            · have hlt : i.val < m' + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hlast
              have hi : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
              rw [hi]
              exact hj₀ ⟨i.val, hlt⟩
          · refine ⟨Fin.last (m' + 1), fun i => ?_⟩
            by_cases hlast : i.val = m' + 1
            · have hi : i = Fin.last (m' + 1) := Fin.ext hlast
              rw [hi]
            · have hlt : i.val < m' + 1 := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt) hlast
              have hi : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
              rw [hi]
              exact Nat.le_trans (Nat.le_of_not_ge hle) (hj₀ ⟨i.val, hlt⟩)

/-- **Pure-`ℕ` Pigeonhole Shrinking Lemma:**
For every nonempty state subset `S`, there is an output letter `a : Fin (k + 1)` such that
`(nextSet M S a).card < S.card` and `(k + 1) * (nextSet M S a).card ≤ k * S.card`. -/
theorem exists_shrinking_char {k : ℕ} {Q : Type} [DecidableEq Q]
    (M : MealyTransducer (Fin k) (Fin (k + 1)) Q) (S : Finset Q) (hS : S.Nonempty) :
    ∃ a : Fin (k + 1),
      (nextSet M S a).card < S.card ∧ (k + 1) * (nextSet M S a).card ≤ k * S.card := by
  let P : Finset (Q × Fin k) := S ×ˢ (Finset.univ : Finset (Fin k))
  let fiber : Fin (k + 1) → Finset (Q × Fin k) :=
    fun a => P.filter (fun p => M.out p.1 p.2 = a)
  have hP_eq : P = (Finset.univ : Finset (Fin (k + 1))).biUnion fiber := by
    ext p
    simp [fiber]
  have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin (k + 1)))) fiber := by
    intro a _ b _ hab
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hpa hpb
    simp only [fiber, Finset.mem_filter] at hpa hpb
    exact hab (hpa.2.symm.trans hpb.2)
  have hsum : ∑ a : Fin (k + 1), (fiber a).card = k * S.card := by
    rw [← Finset.card_biUnion hdisj, ← hP_eq]
    simp [P, Finset.card_product, Nat.mul_comm]
  obtain ⟨a₀, ha₀⟩ := exists_min_fin (Nat.succ_pos k) (fun a => (fiber a).card)
  have hsum_ge : ∀ (s : Finset (Fin (k + 1))) (m : ℕ),
      (∀ a ∈ s, m ≤ (fiber a).card) → s.card * m ≤ ∑ a ∈ s, (fiber a).card := by
    intro s m hm
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.card_insert_of_notMem ha, Finset.sum_insert ha, Nat.add_mul, Nat.one_mul]
        have ha_m := hm a (Finset.mem_insert_self a s)
        have ih_m := ih (fun b hb => hm b (Finset.mem_insert_of_mem hb))
        omega
  have hmul : (k + 1) * (fiber a₀).card ≤ k * S.card := by
    have hcard_univ : (Finset.univ : Finset (Fin (k + 1))).card = k + 1 := Finset.card_fin (k + 1)
    calc
      (k + 1) * (fiber a₀).card = (Finset.univ : Finset (Fin (k + 1))).card * (fiber a₀).card := by
          rw [hcard_univ]
      _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin (k + 1))), (fiber a).card :=
          hsum_ge Finset.univ (fiber a₀).card (fun a _ => ha₀ a)
      _ = k * S.card := hsum
  have hnext_le : (nextSet M S a₀).card ≤ (fiber a₀).card := by
    unfold nextSet
    exact Finset.card_image_le
  have hmul_next : (k + 1) * (nextSet M S a₀).card ≤ k * S.card :=
    Nat.le_trans (Nat.mul_le_mul_left (k + 1) hnext_le) hmul
  have hlt_mul : (k + 1) * (nextSet M S a₀).card < (k + 1) * S.card := by
    have hS_pos : 0 < S.card := hS.card_pos
    exact Nat.lt_of_le_of_lt hmul_next (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self k) hS_pos)
  exact ⟨a₀, Nat.lt_of_mul_lt_mul_left hlt_mul, hmul_next⟩

/-- Recursively builds a finite forbidden output factor from `S` by repeatedly choosing a
shrinking symbol until the reachable state set becomes empty. -/
noncomputable def buildForbiddenFactor {k : ℕ} {Q : Type} [DecidableEq Q]
    (M : MealyTransducer (Fin k) (Fin (k + 1)) Q) (S : Finset Q) :
    List (Fin (k + 1)) :=
  if h : S.Nonempty then
    let a := Classical.choose (exists_shrinking_char M S h)
    a :: buildForbiddenFactor M (nextSet M S a)
  else []
termination_by S.card
decreasing_by
  exact (Classical.choose_spec (exists_shrinking_char M S h)).1

/-- A nonempty state set yields a nonempty forbidden factor. -/
theorem buildForbiddenFactor_length_pos {k : ℕ} {Q : Type} [DecidableEq Q]
    (M : MealyTransducer (Fin k) (Fin (k + 1)) Q) (S : Finset Q) (hS : S.Nonempty) :
    0 < (buildForbiddenFactor M S).length := by
  rw [buildForbiddenFactor]
  simp only [hS, ↓reduceDIte, List.length_cons]
  omega

/-- No infinite run of `M` whose state at step `t` lies in `S` can emit
`buildForbiddenFactor M S` starting at position `t`. -/
theorem forbiddenFactor_not_emitted {k : ℕ} {Q : Type} [DecidableEq Q]
    (M : MealyTransducer (Fin k) (Fin (k + 1)) Q) :
    ∀ (n : ℕ) (S : Finset Q), S.card ≤ n →
      ∀ (B : ℕ → Fin k) (t : ℕ), M.runState B t ∈ S →
        ¬ (∀ (i : ℕ) (hi : i < (buildForbiddenFactor M S).length),
            M.output B (t + i) = (buildForbiddenFactor M S)[i]) := by
  intro n
  induction n with
  | zero =>
      intro S hle _ _ ht _
      have hempty : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
      rw [hempty] at ht
      exact Finset.notMem_empty _ ht
  | succ n ih =>
      intro S hle B t ht hmatch
      rw [buildForbiddenFactor] at hmatch
      by_cases hS : S.Nonempty
      · simp only [hS, ↓reduceDIte] at hmatch
        let a := Classical.choose (exists_shrinking_char M S hS)
        have hlt := (Classical.choose_spec (exists_shrinking_char M S hS)).1
        have hlen_pos : 0 < (a :: buildForbiddenFactor M (nextSet M S a)).length := by simp
        have h0 := hmatch 0 hlen_pos
        simp only [Nat.add_zero, List.getElem_cons_zero] at h0
        have hnext_mem : M.runState B (t + 1) ∈ nextSet M S a := by
          dsimp only [MealyTransducer.runState]
          unfold nextSet
          rw [Finset.mem_image]
          refine ⟨(M.runState B t, B t), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
          exact ⟨ht, h0⟩
        have hS'_le : (nextSet M S a).card ≤ n := by
          have hlt' : (nextSet M S a).card < S.card := hlt
          omega
        apply ih (nextSet M S a) hS'_le B (t + 1) hnext_mem
        intro i hi
        have hi' : i + 1 < (a :: buildForbiddenFactor M (nextSet M S a)).length := by
          simp only [List.length_cons]
          omega
        have hi_match := hmatch (i + 1) hi'
        simp only [List.getElem_cons_succ] at hi_match
        rw [show t + 1 + i = t + (i + 1) by omega]
        exact hi_match
      · have hempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        rw [hempty] at ht
        exact Finset.notMem_empty _ ht

/-! ## Section 4: Countable Enumeration and Strict Hierarchy (`Proposition 5`) -/

/-- Explicit surjection from `ℕ` onto `ℕ × ℕ` decoding `2^n * (2*j + 1)` to `(n, j)`. -/
def decodePos : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | m + 1 =>
      if (m + 1) % 2 = 0 then
        let p := decodePos ((m + 1) / 2)
        (p.1 + 1, p.2)
      else
        (0, m / 2)
termination_by m => m
decreasing_by omega

/-- Explicit right-inverse encoding `(n, j) ↦ 2^n * (2*j + 1)`. -/
def encodePos (n j : ℕ) : ℕ := 2 ^ n * (2 * j + 1)

/-- `decodePos` inverts `encodePos` for every `(n, j)`. -/
theorem decodePos_encodePos (n j : ℕ) : decodePos (encodePos n j) = (n, j) := by
  induction n with
  | zero =>
      dsimp only [encodePos]
      simp only [pow_zero, Nat.one_mul]
      have hsucc : 2 * j + 1 = Nat.succ (2 * j) := rfl
      rw [hsucc, decodePos]
      have hmod : (2 * j + 1) % 2 ≠ 0 := by omega
      simp only [hmod, ↓reduceIte]
      have hdiv : 2 * j / 2 = j := by omega
      rw [hdiv]
  | succ n ih =>
      have hpos : 0 < encodePos n j := by
        dsimp only [encodePos]
        exact Nat.mul_pos (pow_pos (by decide) n) (by omega)
      have hdouble : encodePos (n + 1) j = 2 * encodePos n j := by
        dsimp only [encodePos]
        rw [pow_succ', Nat.mul_assoc]
      have hval : encodePos (n + 1) j = (2 * encodePos n j - 1) + 1 := by omega
      have heven : encodePos (n + 1) j % 2 = 0 := by
        rw [hdouble]
        exact Nat.mul_mod_right 2 (encodePos n j)
      have hhalf : encodePos (n + 1) j / 2 = encodePos n j := by
        rw [hdouble]
        exact Nat.mul_div_right (encodePos n j) (by decide)
      conv_lhs => rw [hval, decodePos]
      rw [← hval]
      simp only [heven, ↓reduceIte, hhalf, ih]

/-- Finite encoding type for all `(n + 1)`-state transducers `Fin k → Fin (k + 1)`. -/
abbrev TransducerCode (k n : ℕ) : Type :=
  Fin (n + 1) × (Fin (n + 1) × Fin k → Fin (n + 1) × Fin (k + 1))

/-- Converts a `TransducerCode k n` into a `MealyTransducer`. -/
def codeToTransducer {k n : ℕ} (c : TransducerCode k n) :
    MealyTransducer (Fin k) (Fin (k + 1)) (Fin (n + 1)) where
  start := c.1
  step q b := (c.2 (q, b)).1
  out q b := (c.2 (q, b)).2

/-- Enumerates all finite-state `MealyTransducer (Fin k) (Fin (k + 1)) (Fin (n + 1))`
across all `n : ℕ`. -/
noncomputable def transducerAt (k idx : ℕ) :
    Σ n : ℕ, MealyTransducer (Fin k) (Fin (k + 1)) (Fin (n + 1)) :=
  match decodePos idx with
  | (n, j) =>
      if h : j < Fintype.card (TransducerCode k n) then
        ⟨n, codeToTransducer ((Fintype.equivFin (TransducerCode k n)).symm ⟨j, h⟩)⟩
      else
        ⟨n, { start := ⟨0, Nat.succ_pos n⟩, step := fun q _ => q,
              out := fun _ _ => ⟨0, Nat.succ_pos k⟩ }⟩

/-- Forbidden factor assigned to the `idx`-th transducer in the enumeration. -/
noncomputable def diagBlock (k idx : ℕ) : List (Fin (k + 1)) :=
  buildForbiddenFactor (transducerAt k idx).2 Finset.univ

/-- Every `diagBlock k idx` is nonempty because `Fin (n + 1)` is nonempty. -/
theorem diagBlock_length_pos (k idx : ℕ) : 0 < (diagBlock k idx).length :=
  buildForbiddenFactor_length_pos _ Finset.univ ⟨0, Finset.mem_univ _⟩

/-- Infinite concatenation of nonempty blocks `f : ℕ → List α`, indexed starting from
block `idx` and character offset `t`. -/
def concatAt {α : Type} (f : ℕ → List α) (hne : ∀ i, 0 < (f i).length)
    (idx t : ℕ) : α :=
  if h : t < (f idx).length then (f idx)[t]
  else concatAt f hne (idx + 1) (t - (f idx).length)
termination_by t
decreasing_by
  have hpos := hne idx
  omega

/-- Cumulative starting offset of block `idx` inside the infinite concatenation of `f`. -/
def blockOffset {α : Type} (f : ℕ → List α) : ℕ → ℕ
  | 0 => 0
  | i + 1 => blockOffset f i + (f i).length

/-- Indexing `concatAt` at `blockOffset f idx + d` lands at block `idx`, offset `d`. -/
theorem concatAt_blockOffset {α : Type} (f : ℕ → List α) (hne : ∀ i, 0 < (f i).length)
    (idx d : ℕ) : concatAt f hne 0 (blockOffset f idx + d) = concatAt f hne idx d := by
  induction idx generalizing d with
  | zero => simp [blockOffset]
  | succ idx ih =>
      dsimp only [blockOffset]
      rw [Nat.add_assoc, ih ((f idx).length + d)]
      rw [concatAt]
      have hnot : ¬ ((f idx).length + d < (f idx).length) := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Diagonal infinite string `diagWord k : ℕ → Fin (k + 1)` concatenating forbidden factors
for all finite-state transducers `Fin k → Fin (k + 1)`. -/
noncomputable def diagWord (k : ℕ) : ℕ → Fin (k + 1) :=
  concatAt (diagBlock k) (diagBlock_length_pos k) 0

/-- **Proposition 5 (Transducer Diagonalization):**
For every `k : ℕ`, every finite-state `MealyTransducer (Fin k) (Fin (k + 1)) Q`, and every
infinite input `B : ℕ → Fin k`, the output stream `M.output B` differs from `diagWord k`. -/
theorem proposition5_diagonal_transducer (k : ℕ) {Q : Type} [Fintype Q]
    (M : MealyTransducer (Fin k) (Fin (k + 1)) Q) (B : ℕ → Fin k) :
    M.output B ≠ diagWord k := by
  have hQ_pos : 0 < Fintype.card Q := Fintype.card_pos_iff.mpr ⟨M.start⟩
  let n := Fintype.card Q - 1
  have hcard : Fintype.card Q = n + 1 := by omega
  let e : Q ≃ Fin (n + 1) := (Fintype.equivFin Q).trans (finCongr hcard)
  let M' := M.mapEquiv e
  let c : TransducerCode k n := (M'.start, fun p => (M'.step p.1 p.2, M'.out p.1 p.2))
  let jFin := Fintype.equivFin (TransducerCode k n) c
  let idx := encodePos n jFin.val
  have htrans : transducerAt k idx = ⟨n, M'⟩ := by
    dsimp only [transducerAt]
    have hdec : decodePos idx = (n, jFin.val) := decodePos_encodePos n jFin.val
    rw [hdec]
    simp only [jFin.isLt, ↓reduceDIte]
    have heta : (⟨jFin.val, jFin.isLt⟩ : Fin (Fintype.card (TransducerCode k n))) = jFin :=
      Fin.eta jFin jFin.isLt
    rw [heta]
    dsimp only [jFin]
    rw [Equiv.symm_apply_apply]
    rfl
  intro heq
  have hout_eq : M'.output B = diagWord k := (M.mapEquiv_output e B).trans heq
  have hblock_eq : diagBlock k idx = buildForbiddenFactor M' Finset.univ := by
    dsimp only [diagBlock]
    rw [htrans]
  have hmatch : ∀ (i : ℕ) (hi : i < (buildForbiddenFactor M' Finset.univ).length),
      M'.output B (blockOffset (diagBlock k) idx + i) =
        (buildForbiddenFactor M' Finset.univ)[i] := by
    intro i hi
    rw [hout_eq]
    dsimp only [diagWord]
    rw [concatAt_blockOffset (diagBlock k) (diagBlock_length_pos k) idx i, concatAt]
    have hi' : i < (diagBlock k idx).length := by simpa only [hblock_eq] using hi
    simp only [hi', ↓reduceDIte]
    simp only [hblock_eq]
  exact forbiddenFactor_not_emitted M' (Fintype.card (Fin (n + 1))) Finset.univ
    (Finset.card_le_univ _) B (blockOffset (diagBlock k) idx) (Finset.mem_univ _) hmatch

/-- **`Pref(diagWord k)` Is Not in `REGA k`:**
For every `k : ℕ`, `prefLang (diagWord k)` cannot be recognized with `k`-letter advice. -/
theorem pref_diagWord_not_rega (k : ℕ) : ¬ REGA k (prefLang (diagWord k)) := by
  rintro ⟨B, Q, hQ, M, hM⟩
  obtain ⟨hstart, hout⟩ := automatonToTransducer_output M hM
  exact proposition5_diagonal_transducer k (automatonToTransducer M hstart) B hout

/-- **Proposition 5 (Strict Advice-Alphabet Hierarchy, `k ≥ 1`):**
For every `k ≥ 1`, `REGA k` is a strict subset of `REGA (k + 1)`, witnessed explicitly by
`prefLang (diagWord k) ∈ REGA (k + 1) \ REGA k`. -/
theorem proposition5_rega_strict_hierarchy {k : ℕ} (_hk : 1 ≤ k) :
    (∀ {α : Type} (L : List α → Bool), REGA k L → REGA (k + 1) L) ∧
    (∃ L : List (Fin (k + 1)) → Bool, REGA (k + 1) L ∧ ¬ REGA k L) :=
  ⟨fun _ h => rega_mono (Nat.le_succ k) h,
   ⟨prefLang (diagWord k), prefLang_rega (diagWord k), pref_diagWord_not_rega k⟩⟩

private theorem rega_one_allTrue : REGA 1 (fun _ : List (Fin 1) => true) := by
  let M : AdviceAutomaton (Fin 1) (Fin 1) Bool :=
    { start := true, step := fun _ _ _ => true, accept := id }
  refine ⟨fun _ => 0, Bool, inferInstance, M, ?_⟩
  funext w
  dsimp only [AdviceAutomaton.lang, AdviceAutomaton.eval, AdviceAutomaton.run]
  have hrun : ∀ (i : ℕ) (u : List (Fin 1)), M.runFrom (fun _ => 0) i true u = true := by
    intro i u
    induction u generalizing i with
    | nil => rfl
    | cons a u ih => exact ih (i + 1)
  rw [hrun 0 w]
  rfl

/-- At `k = 0`, `REGA 0 = ∅` is strictly contained in `REGA 1` (classical regular languages),
even though no infinite advice strings exist over `Fin 0`. -/
theorem rega_zero_ssubset_one :
    (∀ {α : Type} (L : List α → Bool), REGA 0 L → REGA 1 L) ∧
    (∃ L : List (Fin 1) → Bool, REGA 1 L ∧ ¬ REGA 0 L) :=
  ⟨fun _ h => False.elim (rega_zero_empty _ h),
   ⟨fun _ => true, rega_one_allTrue, rega_zero_empty _⟩⟩

/-! ## Section 5: Boundary Witnesses and Negative Controls -/

/-- Concrete boundary witness: at `k = 0`, `REGA 0` contains no language whatsoever (not even
the constant `true` language), so the `k ≥ 1` hypothesis in the transducer hierarchy guards
against vacuous `Γ = Fin 0` instantiation. -/
theorem negControl_e1_k_zero_empty :
    (¬ REGA 0 (fun _ : List (Fin 1) => true)) ∧
    REGA 1 (fun _ : List (Fin 1) => true) :=
  ⟨rega_zero_empty _, rega_one_allTrue⟩

/-- Concrete boundary witness for `Q \ F` handling in `M ↦ M*`: an explicit 2-state
`AdviceAutomaton` accepting `prefLang (fun _ => 0)` over `Fin 2` whose rejecting sink state
`1 ∉ F` has no accepting outgoing transition, showing why restricting `M*` to `AccState M`
is necessary to obtain a total deterministic transducer. -/
theorem negControl_p2_1_sink_outside_accepting :
    let A : ℕ → Fin 2 := fun _ => 0
    let M : AdviceAutomaton (Fin 2) (Fin 1) (Fin 2) :=
      { start := 0
        step := fun q _ a => if q = 0 && a == 0 then 0 else 1
        accept := fun q => q == 0 }
    M.lang (fun _ => 0) = prefLang A ∧
    (∀ b a, M.accept (M.step 1 b a) = false) := by
  dsimp only
  let M : AdviceAutomaton (Fin 2) (Fin 1) (Fin 2) :=
    { start := 0
      step := fun q _ a => if q = 0 && a == 0 then 0 else 1
      accept := fun q => q == 0 }
  refine ⟨?_, fun _ a => by decide +revert⟩
  funext w
  dsimp only [AdviceAutomaton.lang, AdviceAutomaton.eval, AdviceAutomaton.run]
  have hrun : ∀ (i : ℕ) (q : Fin 2) (u : List (Fin 2)),
      (M.runFrom (fun _ => 0) i q u == 0) =
        (decide (q = 0) && prefAux (fun _ => 0) i u) := by
    intro i q u
    induction u generalizing i q with
    | nil =>
        simp only [AdviceAutomaton.runFrom_nil, prefAux_nil, Bool.and_true]
        cases q using Fin.cases with
        | zero => decide
        | succ m =>
            have hm : m = 0 := Fin.eq_zero m
            subst hm
            decide
    | cons a u ih =>
        rw [AdviceAutomaton.runFrom_cons]
        dsimp only [M]
        rw [ih (i + 1) (if q = 0 && a == 0 then 0 else 1)]
        simp only [prefAux_cons]
        cases q using Fin.cases <;> cases a using Fin.cases <;> simp
  have hres := hrun 0 0 w
  simpa only [decide_true, Bool.true_and, prefLang] using hres

end PNP.KruckmanRSZ12AdviceHierarchyTheorem
