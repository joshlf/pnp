/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ang87ObservationTableCore
import Mathlib.Data.Finset.Card

/-!
# Angluin's `L*` Exact DFA Learning Algorithm, Polynomial Bounds & Necessity of `MQ + EQ`

This module formalizes the complete main theorem, polynomial membership-query bound,
adversarial lower bounds, and verified concrete execution traces of Dana Angluin's `L*`
algorithm (*Learning regular sets from queries and counterexamples*, *Inf. Comput.*
75(2):87–106, 1987, `doi:10.1016/0890-5401(87)90052-6`):

1. **Minimally Adequate Teacher (`MAT`) & Cached `L*` Learner (`lstarLearn`):**
   Models `MAT` (`mq : List α → Bool`, `eq : ∀ {k}, AngDFA α (Fin k) → Option (List α)`)
   with `CorrectMAT L m mat` (counterexamples of length `≤ m`), and implements the
   computable `L*` learner `lstarLearn` maintaining a deduplicated membership-query cache
   `cache : List (List α × Bool)` so no string is ever queried twice.
2. **Flagship Theorem 1 (`angluin87_lstar_terminates_exact`):**
   For any regular language `L` recognized by an `n`-state DFA `M : AngDFA α Q`, `lstarLearn`
   terminates within `n - 1` counterexamples (`≤ n` total `EQ` queries including the final
   accepting query), returning a DFA `H` that is exact (`H.lang = L`) and minimal
   (`k = nerodeIndex L ≤ n`).
3. **Flagship Theorem 2 (`angluin87_lstar_poly_mq_bound`):**
   Proves unconditionally that the total number of distinct membership queries issued by
   `lstarLearn` is at most `(1 + alpha.length) * (n + (n - 1) * m) * n` (and hence at most
   `(1 + alpha.length) * (m + 1) * n ^ 2`, i.e., `O(|Σ| · m · n²)`).
4. **Necessity of Both `MQ` and `EQ` (`angluin87_mq_only_impossible`,
   `angluin87_eq_only_impossible`):**
   - **Exponential `MQ`-Only Lower Bound:** Any adaptive `MQ`-only learner making `< 2^n - 1`
     queries fails on some singleton language `L_w = {w}` (`|w| = n`, recognized by the
     `(n + 2)`-state DFA `singletonDFA w`), and any making `< 2^n` queries fails on
     `{∅} ∪ {L_w | |w| = n}`.
   - **Exponential Proper-`EQ`-Only Lower Bound:** Any adaptive learner using only proper
     (or nonempty) DFA equivalence queries making `< 2^n - 1` queries fails on some
     singleton language `L_w = {w}` (`|w| = n`).
5. **Verified Concrete `L*` Runs (Non-Vacuity):**
   Kernel-verified end-to-end `L*` runs on `EVEN_ONES` (`2` states), `DIV3_BINARY` (`3` states),
   and `CONTAINS_01` (`3` states), recovering each exact minimal DFA.
-/

set_option autoImplicit false

namespace PNP.Ang87LStarLearningTheorem

open PNP.Ang87DFAMyhillNerodeCore
open PNP.Ang87ObservationTableCore

/-! ## Section 1: Minimally Adequate Teacher (`MAT`) & Cached `L*` Algorithm -/

/-- Minimally Adequate Teacher (`MAT`) oracle for alphabet `α`: membership oracle `mq` and
equivalence oracle `eq` over finite-state hypotheses `AngDFA α (Fin k)`. -/
structure MAT (α : Type) where
  -- Membership query oracle.
  mq : List α → Bool
  -- Equivalence query oracle returning `none` if equivalent or `some γ` counterexample.
  eq : ∀ {k : Nat}, AngDFA α (Fin k) → Option (List α)

/-- Soundness and counterexample length bound `m` for a `MAT` relative to target `L`. -/
def CorrectMAT {α : Type} (L : List α → Bool) (m : Nat) (mat : MAT α) : Prop :=
  (∀ w : List α, mat.mq w = L w) ∧
  (∀ {k : Nat} (H : AngDFA α (Fin k)), mat.eq H = none ↔ H.lang = L) ∧
  (∀ {k : Nat} (H : AngDFA α (Fin k)) {γ : List α},
    mat.eq H = some γ → H.eval γ ≠ L γ ∧ γ.length ≤ m)

/-- Execution state of Angluin's `L*` algorithm with deduplicated `MQ` cache and exact
query/step counters. -/
structure LStarState (α : Type) where
  -- Prefix-closed access rows.
  S : List (List α)
  -- Suffix-closed distinguishing columns.
  E : List (List α)
  -- Deduplicated cache of `(word, mq word)` pairs queried so far.
  cache : List (List α × Bool)
  -- Number of table-closing additions executed.
  closeCount : Nat
  -- Number of consistency-resolution additions executed.
  consCount : Nat
  -- Number of counterexamples processed.
  ceCount : Nat
  -- Total number of equivalence queries issued (including final `none` query).
  eqCount : Nat

/-- View an `LStarState` as an observation table backed by `cache`. -/
def LStarState.cacheEval {α : Type} [DecidableEq α] (cache : List (List α × Bool))
    (w : List α) : Bool :=
  match cache.find? (fun p => p.1 == w) with
  | some p => p.2
  | none => false

/-- Observation table induced by `st.S`, `st.E`, and cached membership answers `st.cache`. -/
def LStarState.toTable {α : Type} [DecidableEq α] (st : LStarState α) : ObsTable α :=
  ⟨st.S, st.E, LStarState.cacheEval st.cache⟩

/-- Ideal observation table backed directly by target language `L`. -/
def idealTable {α : Type} (L : List α → Bool) (st : LStarState α) : ObsTable α :=
  ⟨st.S, st.E, L⟩

/-- Query `w` through `mat.mq` only if `w` is not already cached. -/
def queryWord {α : Type} [DecidableEq α] (mat : MAT α)
    (cache : List (List α × Bool)) (w : List α) : List (List α × Bool) :=
  if cache.any (fun p => p.1 == w) then cache else (w, mat.mq w) :: cache

/-- Populate the cache on all upper entries `(s ++ e)` and lower entries `(s ++ [a] ++ e)`. -/
def fillTableCache {α : Type} [DecidableEq α] (alpha : List α) (mat : MAT α)
    (S E : List (List α)) (cache : List (List α × Bool)) : List (List α × Bool) :=
  let cache1 := S.foldl (fun c s => E.foldl (fun c' e => queryWord mat c' (s ++ e)) c) cache
  S.foldl (fun c s =>
    alpha.foldl (fun c1 a =>
      E.foldl (fun c2 e => queryWord mat c2 (s ++ [a] ++ e)) c1) c) cache1

/-- Initial `L*` state with `S = [[]]`, `E = [[]]`, and populated initial cache. -/
def initLStarState {α : Type} [DecidableEq α] (alpha : List α) (mat : MAT α) :
    LStarState α :=
  ⟨[[]], [[]], fillTableCache alpha mat [[]] [[]] [], 0, 0, 0, 0⟩

/-- Inner repair loop of `L*`: repeatedly resolves non-closedness or non-consistency
up to `repairFuel` steps, updating `S`, `E`, `cache`, and `closeCount`/`consCount`. -/
def lstarRepair {α : Type} [DecidableEq α] :
    Nat → List α → MAT α → LStarState α → LStarState α
  | 0, _, _, st => st
  | fuel + 1, alpha, mat, st =>
      let tbl := st.toTable
      match findUnclosed alpha tbl with
      | some (s, a) =>
          let S' := (s ++ [a]) :: st.S
          let c' := fillTableCache alpha mat S' st.E st.cache
          lstarRepair fuel alpha mat ⟨S', st.E, c', st.closeCount + 1, st.consCount,
            st.ceCount, st.eqCount⟩
      | none =>
          match findInconsistent alpha tbl with
          | some (_, _, a, e) =>
              let E' := (a :: e) :: st.E
              let c' := fillTableCache alpha mat st.S E' st.cache
              lstarRepair fuel alpha mat ⟨st.S, E', c', st.closeCount, st.consCount + 1,
                st.ceCount, st.eqCount⟩
          | none => st

/-- Output bundle returned by `lstarLearn`: state count `k`, hypothesis DFA `H`, and final
`LStarState` with exact query counts. -/
structure LStarResult (α : Type) where
  -- Number of states of the learned hypothesis DFA.
  stateCount : Nat
  -- Learned finite-state hypothesis DFA.
  hyp : AngDFA α (Fin stateCount)
  -- Final internal learner state recording `MQ` cache and `EQ` count.
  finalState : LStarState α

/-- Outer equivalence-query loop of `L*` with explicit `eqFuel` and `repairFuel`. -/
def lstarLoop {α : Type} [DecidableEq α] :
    Nat → Nat → List α → MAT α → LStarState α → Option (LStarResult α)
  | 0, _, _, _, _ => none
  | eqFuel + 1, repairFuel, alpha, mat, st =>
      let st1 := lstarRepair repairFuel alpha mat st
      if hpos : 0 < distinctRows st1.toTable then
        let H := tableToDFA st1.toTable hpos
        let eqCnt := st1.eqCount + 1
        match mat.eq H with
        | none =>
            some ⟨distinctRows st1.toTable, H,
              ⟨st1.S, st1.E, st1.cache, st1.closeCount, st1.consCount, st1.ceCount, eqCnt⟩⟩
        | some γ =>
            let S' := addPrefixesList st1.S γ
            let c' := fillTableCache alpha mat S' st1.E st1.cache
            lstarLoop eqFuel repairFuel alpha mat
              ⟨S', st1.E, c', st1.closeCount, st1.consCount, st1.ceCount + 1, eqCnt⟩
      else none

/-- Computable `L*` learner parameterized by target state bound `bound`: initializes
`(S = [[]], E = [[]])` and runs at most `bound` equivalence queries and `bound` repair
steps per round. -/
def lstarLearn {α : Type} [DecidableEq α] (bound : Nat) (alpha : List α) (mat : MAT α) :
    Option (LStarResult α) :=
  lstarLoop bound bound alpha mat (initLStarState alpha mat)

/-! ## Section 2: Cache Coverage, Table Equivalence & Invariants -/

/-- Exact invariant connecting `st.cache` to target `L` and table domain `(S ∪ S·alpha)·E`. -/
def CacheInv {α : Type} (alpha : List α) (L : List α → Bool) (st : LStarState α) : Prop :=
  (st.cache.map Prod.fst).Nodup ∧
  (∀ p ∈ st.cache, p.2 = L p.1) ∧
  (∀ p ∈ st.cache,
    (∃ s ∈ st.S, ∃ e ∈ st.E, p.1 = s ++ e) ∨
    (∃ s ∈ st.S, ∃ a ∈ alpha, ∃ e ∈ st.E, p.1 = s ++ [a] ++ e)) ∧
  (∀ s ∈ st.S, ∀ e ∈ st.E, ∃ b, (s ++ e, b) ∈ st.cache) ∧
  (∀ s ∈ st.S, ∀ a ∈ alpha, ∀ e ∈ st.E, ∃ b, (s ++ [a] ++ e, b) ∈ st.cache)

private theorem find?_eq_some_of_mem_nodup {α : Type} [DecidableEq α]
    {cache : List (List α × Bool)} (hnd : (cache.map Prod.fst).Nodup)
    {w : List α} {b : Bool} (hm : (w, b) ∈ cache) :
    cache.find? (fun p => p.1 == w) = some (w, b) := by
  induction cache with
  | nil => cases hm
  | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      simp only [List.find?_cons]
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp
      · have hne : p.1 ≠ w := fun heq => hnd.1 (heq ▸ List.mem_map.mpr ⟨(w, b), hm', rfl⟩)
        have hbeq : (p.1 == w) = false := beq_false_of_ne hne
        rw [hbeq]
        exact ih hnd.2 hm'

private theorem queryWord_mem_old {α : Type} [DecidableEq α] (mat : MAT α)
    (cache : List (List α × Bool)) (w : List α) {p : List α × Bool} (hp : p ∈ cache) :
    p ∈ queryWord mat cache w := by
  unfold queryWord
  split_ifs
  · exact hp
  · exact List.mem_cons_of_mem _ hp

private theorem queryWord_covers_self {α : Type} [DecidableEq α] (mat : MAT α)
    (cache : List (List α × Bool)) (w : List α) :
    ∃ b, (w, b) ∈ queryWord mat cache w := by
  unfold queryWord
  split_ifs with hAny
  · obtain ⟨p, hp_mem, hp_eq⟩ := List.any_eq_true.mp hAny
    have hw : p.1 = w := eq_of_beq hp_eq
    refine ⟨p.2, ?_⟩
    simpa only [← hw, Prod.eta] using hp_mem
  · exact ⟨mat.mq w, List.mem_cons_self⟩

private theorem queryWord_preserves {α : Type} [DecidableEq α]
    {L : List α → Bool} {mat : MAT α} (hmq : ∀ w, mat.mq w = L w)
    (cache : List (List α × Bool)) (w : List α)
    (hnd : (cache.map Prod.fst).Nodup)
    (hsound : ∀ p ∈ cache, p.2 = L p.1) :
    ((queryWord mat cache w).map Prod.fst).Nodup ∧
    (∀ p ∈ queryWord mat cache w, p.2 = L p.1) ∧
    (∀ p ∈ queryWord mat cache w, p ∈ cache ∨ p.1 = w) := by
  unfold queryWord
  split_ifs with hAny
  · exact ⟨hnd, hsound, fun p hp => Or.inl hp⟩
  · have hnot_mem : w ∉ cache.map Prod.fst := by
      intro hm
      obtain ⟨p, hp_mem, hp_eq⟩ := List.mem_map.mp hm
      apply hAny
      exact List.any_eq_true.mpr ⟨p, hp_mem, beq_iff_eq.mpr hp_eq⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.map_cons, List.nodup_cons]
      exact ⟨hnot_mem, hnd⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hmq w
      · exact hsound p hp'
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact Or.inr rfl
      · exact Or.inl hp'

private theorem foldl_queryWord_preserves {α β : Type} [DecidableEq α]
    {L : List α → Bool} {mat : MAT α} (hmq : ∀ w, mat.mq w = L w)
    (P : List α → Prop) (xs : List β) (g : β → List α)
    (hg : ∀ x ∈ xs, P (g x)) (cache : List (List α × Bool))
    (hnd : (cache.map Prod.fst).Nodup)
    (hsound : ∀ p ∈ cache, p.2 = L p.1)
    (hdom : ∀ p ∈ cache, P p.1) :
    let out := xs.foldl (fun c x => queryWord mat c (g x)) cache
    (out.map Prod.fst).Nodup ∧
    (∀ p ∈ out, p.2 = L p.1) ∧
    (∀ p ∈ out, P p.1) ∧
    (∀ p ∈ cache, p ∈ out) ∧
    (∀ x ∈ xs, ∃ b, (g x, b) ∈ out) := by
  induction xs generalizing cache with
  | nil =>
      refine ⟨hnd, hsound, hdom, fun _ hp => hp, fun _ hx => by cases hx⟩
  | cons x xs ih =>
      simp only [List.foldl_cons]
      have hxP : P (g x) := hg x List.mem_cons_self
      have hq := queryWord_preserves hmq cache (g x) hnd hsound
      have hdom' : ∀ p ∈ queryWord mat cache (g x), P p.1 := by
        intro p hp
        rcases hq.2.2 p hp with hp_old | hp_new
        · exact hdom p hp_old
        · exact hp_new ▸ hxP
      have hrec := ih (fun y hy => hg y (List.mem_cons_of_mem x hy))
        (queryWord mat cache (g x)) hq.1 hq.2.1 hdom'
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
      · intro p hp
        exact hrec.2.2.2.1 p (queryWord_mem_old mat cache (g x) hp)
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · obtain ⟨b, hb⟩ := queryWord_covers_self mat cache (g y)
          exact ⟨b, hrec.2.2.2.1 (g y, b) hb⟩
        · exact hrec.2.2.2.2 y hy'

private theorem fillTableCache_preserves {α : Type} [DecidableEq α]
    (alpha : List α) (L : List α → Bool) (mat : MAT α) (hmq : ∀ w, mat.mq w = L w)
    (S E : List (List α)) (cache : List (List α × Bool))
    (hnd : (cache.map Prod.fst).Nodup)
    (hsound : ∀ p ∈ cache, p.2 = L p.1)
    (hdom : ∀ p ∈ cache,
      (∃ s ∈ S, ∃ e ∈ E, p.1 = s ++ e) ∨
      (∃ s ∈ S, ∃ a ∈ alpha, ∃ e ∈ E, p.1 = s ++ [a] ++ e)) :
    let out := fillTableCache alpha mat S E cache
    (out.map Prod.fst).Nodup ∧
    (∀ p ∈ out, p.2 = L p.1) ∧
    (∀ p ∈ out,
      (∃ s ∈ S, ∃ e ∈ E, p.1 = s ++ e) ∨
      (∃ s ∈ S, ∃ a ∈ alpha, ∃ e ∈ E, p.1 = s ++ [a] ++ e)) ∧
    (∀ s ∈ S, ∀ e ∈ E, ∃ b, (s ++ e, b) ∈ out) ∧
    (∀ s ∈ S, ∀ a ∈ alpha, ∀ e ∈ E, ∃ b, (s ++ [a] ++ e, b) ∈ out) := by
  let P : List α → Prop := fun w =>
    (∃ s ∈ S, ∃ e ∈ E, w = s ++ e) ∨ (∃ s ∈ S, ∃ a ∈ alpha, ∃ e ∈ E, w = s ++ [a] ++ e)
  have hstep1 : ∀ (Ss : List (List α)) (c : List (List α × Bool)),
      (∀ s ∈ Ss, s ∈ S) →
      (c.map Prod.fst).Nodup → (∀ p ∈ c, p.2 = L p.1) → (∀ p ∈ c, P p.1) →
      let out1 := Ss.foldl (fun c0 s => E.foldl (fun c' e => queryWord mat c' (s ++ e)) c0) c
      (out1.map Prod.fst).Nodup ∧ (∀ p ∈ out1, p.2 = L p.1) ∧ (∀ p ∈ out1, P p.1) ∧
      (∀ p ∈ c, p ∈ out1) ∧ (∀ s ∈ Ss, ∀ e ∈ E, ∃ b, (s ++ e, b) ∈ out1) := by
    intro Ss
    induction Ss with
    | nil =>
        intro c _ h1 h2 h3
        exact ⟨h1, h2, h3, fun _ hp => hp, fun _ hs => by cases hs⟩
    | cons s Ss ih =>
        intro c hSs h1 h2 h3
        simp only [List.foldl_cons]
        have hsS : s ∈ S := hSs s List.mem_cons_self
        have hinner := foldl_queryWord_preserves hmq P E (fun e => s ++ e)
          (fun e he => Or.inl ⟨s, hsS, e, he, rfl⟩) c h1 h2 h3
        have hrec := ih _ (fun x hx => hSs x (List.mem_cons_of_mem s hx))
          hinner.1 hinner.2.1 hinner.2.2.1
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
        · intro p hp; exact hrec.2.2.2.1 p (hinner.2.2.2.1 p hp)
        · intro x hx e he
          rcases List.mem_cons.mp hx with rfl | hx'
          · obtain ⟨b, hb⟩ := hinner.2.2.2.2 e he
            exact ⟨b, hrec.2.2.2.1 (x ++ e, b) hb⟩
          · exact hrec.2.2.2.2 x hx' e he
  have h1 := hstep1 S cache (fun _ hs => hs) hnd hsound hdom
  let c1 := S.foldl (fun c0 s => E.foldl (fun c' e => queryWord mat c' (s ++ e)) c0) cache
  have hstep2 : ∀ (Ss : List (List α)) (c : List (List α × Bool)),
      (∀ s ∈ Ss, s ∈ S) →
      (c.map Prod.fst).Nodup → (∀ p ∈ c, p.2 = L p.1) → (∀ p ∈ c, P p.1) →
      let out2 := Ss.foldl (fun c0 s =>
        alpha.foldl (fun c1 a => E.foldl (fun c2 e => queryWord mat c2 (s ++ [a] ++ e)) c1) c0) c
      (out2.map Prod.fst).Nodup ∧ (∀ p ∈ out2, p.2 = L p.1) ∧ (∀ p ∈ out2, P p.1) ∧
      (∀ p ∈ c, p ∈ out2) ∧
      (∀ s ∈ Ss, ∀ a ∈ alpha, ∀ e ∈ E, ∃ b, (s ++ [a] ++ e, b) ∈ out2) := by
    intro Ss
    induction Ss with
    | nil =>
        intro c _ h1' h2' h3'
        exact ⟨h1', h2', h3', fun _ hp => hp, fun _ hs => by cases hs⟩
    | cons s Ss ih =>
        intro c hSs h1' h2' h3'
        simp only [List.foldl_cons]
        have hsS : s ∈ S := hSs s List.mem_cons_self
        have halpha_step : ∀ (As : List α) (c0 : List (List α × Bool)),
            (∀ a ∈ As, a ∈ alpha) →
            (c0.map Prod.fst).Nodup → (∀ p ∈ c0, p.2 = L p.1) → (∀ p ∈ c0, P p.1) →
            let outa := As.foldl (fun c1 a =>
              E.foldl (fun c2 e => queryWord mat c2 (s ++ [a] ++ e)) c1) c0
            (outa.map Prod.fst).Nodup ∧ (∀ p ∈ outa, p.2 = L p.1) ∧ (∀ p ∈ outa, P p.1) ∧
            (∀ p ∈ c0, p ∈ outa) ∧
            (∀ a ∈ As, ∀ e ∈ E, ∃ b, (s ++ [a] ++ e, b) ∈ outa) := by
          intro As
          induction As with
          | nil =>
              intro c0 _ ha1 ha2 ha3
              exact ⟨ha1, ha2, ha3, fun _ hp => hp, fun _ ha => by cases ha⟩
          | cons a As iha =>
              intro c0 hAs ha1 ha2 ha3
              simp only [List.foldl_cons]
              have ha_mem : a ∈ alpha := hAs a List.mem_cons_self
              have hinnerE := foldl_queryWord_preserves hmq P E (fun e => s ++ [a] ++ e)
                (fun e he => Or.inr ⟨s, hsS, a, ha_mem, e, he, rfl⟩) c0 ha1 ha2 ha3
              have hrecA := iha _ (fun b hb => hAs b (List.mem_cons_of_mem a hb))
                hinnerE.1 hinnerE.2.1 hinnerE.2.2.1
              refine ⟨hrecA.1, hrecA.2.1, hrecA.2.2.1, ?_, ?_⟩
              · intro p hp; exact hrecA.2.2.2.1 p (hinnerE.2.2.2.1 p hp)
              · intro b hb e he
                rcases List.mem_cons.mp hb with rfl | hb'
                · obtain ⟨bv, hbv⟩ := hinnerE.2.2.2.2 e he
                  exact ⟨bv, hrecA.2.2.2.1 (s ++ [b] ++ e, bv) hbv⟩
                · exact hrecA.2.2.2.2 b hb' e he
        have ha_res := halpha_step alpha c (fun _ ha => ha) h1' h2' h3'
        have hrec := ih _ (fun x hx => hSs x (List.mem_cons_of_mem s hx))
          ha_res.1 ha_res.2.1 ha_res.2.2.1
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_, ?_⟩
        · intro p hp; exact hrec.2.2.2.1 p (ha_res.2.2.2.1 p hp)
        · intro x hx a ha e he
          rcases List.mem_cons.mp hx with rfl | hx'
          · obtain ⟨bv, hbv⟩ := ha_res.2.2.2.2 a ha e he
            exact ⟨bv, hrec.2.2.2.1 (x ++ [a] ++ e, bv) hbv⟩
          · exact hrec.2.2.2.2 x hx' a ha e he
  have h2 := hstep2 S c1 (fun _ hs => hs) h1.1 h1.2.1 h1.2.2.1
  refine ⟨h2.1, h2.2.1, h2.2.2.1, ?_, h2.2.2.2.2⟩
  intro s hs e he
  obtain ⟨bv, hbv⟩ := h1.2.2.2.2 s hs e he
  exact ⟨bv, h2.2.2.2.1 (s ++ e, bv) hbv⟩

private theorem cacheEval_eq_of_mem {α : Type} [DecidableEq α]
    {L : List α → Bool} {cache : List (List α × Bool)}
    (hnd : (cache.map Prod.fst).Nodup)
    (hsound : ∀ p ∈ cache, p.2 = L p.1)
    {w : List α} {b : Bool} (hm : (w, b) ∈ cache) :
    LStarState.cacheEval cache w = L w := by
  unfold LStarState.cacheEval
  rw [find?_eq_some_of_mem_nodup hnd hm]
  exact hsound (w, b) hm

private theorem toTable_rowSig_eq_ideal {α : Type} [DecidableEq α]
    (alpha : List α) (L : List α → Bool) (st : LStarState α) (hCov : CacheInv alpha L st) :
    (∀ s ∈ st.S, rowSig st.toTable s = rowSig (idealTable L st) s) ∧
    (∀ s ∈ st.S, ∀ a ∈ alpha,
      rowSig st.toTable (s ++ [a]) = rowSig (idealTable L st) (s ++ [a])) := by
  constructor
  · intro s hs
    unfold rowSig
    refine List.map_congr_left fun e he => ?_
    obtain ⟨b, hb⟩ := hCov.2.2.2.1 s hs e he
    exact cacheEval_eq_of_mem hCov.1 hCov.2.1 hb
  · intro s hs a ha
    unfold rowSig
    refine List.map_congr_left fun e he => ?_
    obtain ⟨b, hb⟩ := hCov.2.2.2.2 s hs a ha e he
    change LStarState.cacheEval st.cache (s ++ [a] ++ e) = L ((s ++ [a]) ++ e)
    rw [List.append_assoc] at hb ⊢
    exact cacheEval_eq_of_mem hCov.1 hCov.2.1 hb

private theorem distinctRows_toTable_eq_ideal {α : Type} [DecidableEq α]
    (alpha : List α) (L : List α → Bool) (st : LStarState α) (hCov : CacheInv alpha L st) :
    distinctRows st.toTable = distinctRows (idealTable L st) := by
  have hrow := (toTable_rowSig_eq_ideal alpha L st hCov).1
  have hmap : st.S.map (rowSig st.toTable) = st.S.map (rowSig (idealTable L st)) :=
    List.map_congr_left hrow
  unfold distinctRows distinctRowList
  change ((st.S.map (rowSig st.toTable)).dedup).length =
    ((st.S.map (rowSig (idealTable L st))).dedup).length
  rw [hmap]

private theorem ideal_isClosed_of_findUnclosed_none {α : Type} [DecidableEq α]
    (alpha : List α) (L : List α → Bool) (st : LStarState α) (hCov : CacheInv alpha L st)
    (hnone : findUnclosed alpha st.toTable = none) :
    IsClosed alpha (idealTable L st) := by
  have hcl := (findUnclosed_none_iff alpha st.toTable).mp hnone
  have hrow := toTable_rowSig_eq_ideal alpha L st hCov
  intro s hs a ha
  obtain ⟨s', hs', heq⟩ := hcl s hs a ha
  refine ⟨s', hs', ?_⟩
  rw [← hrow.2 s hs a ha, ← hrow.1 s' hs']
  exact heq

private theorem ideal_isConsistent_of_findInconsistent_none {α : Type} [DecidableEq α]
    (alpha : List α) (L : List α → Bool) (st : LStarState α) (hCov : CacheInv alpha L st)
    (hnone : findInconsistent alpha st.toTable = none) :
    IsConsistent alpha (idealTable L st) := by
  have hcon := (findInconsistent_none_iff alpha st.toTable).mp hnone
  have hrow := toTable_rowSig_eq_ideal alpha L st hCov
  intro s₁ hs₁ s₂ hs₂ heq a ha
  have heq' : rowSig st.toTable s₁ = rowSig st.toTable s₂ := by
    rw [hrow.1 s₁ hs₁, hrow.1 s₂ hs₂]; exact heq
  have hext := hcon s₁ hs₁ s₂ hs₂ heq' a ha
  rw [← hrow.2 s₁ hs₁ a ha, ← hrow.2 s₂ hs₂ a ha]
  exact hext

/-- Bundle of structural, progress, and size invariants maintained across `L*` iterations. -/
private def LStarInv {α : Type} [DecidableEq α] (alpha : List α) (L : List α → Bool)
    (m n : Nat) (st : LStarState α) : Prop :=
  ValidTable (idealTable L st) ∧
  CacheInv alpha L st ∧
  1 + st.closeCount + st.consCount ≤ distinctRows (idealTable L st) ∧
  distinctRows (idealTable L st) ≤ n ∧
  st.S.length ≤ 1 + st.closeCount + st.ceCount * m ∧
  st.E.length = 1 + st.consCount

private theorem initLStarState_inv {α : Type} [DecidableEq α]
    (alpha : List α) (L : List α → Bool) (m n : Nat) (mat : MAT α)
    (hmq : ∀ w, mat.mq w = L w) (hn : 1 ≤ n) :
    LStarInv alpha L m n (initLStarState alpha mat) := by
  have hfill := fillTableCache_preserves alpha L mat hmq [[]] [[]] []
    List.nodup_nil (fun _ h => by cases h) (fun _ h => by cases h)
  have hvalid : ValidTable (idealTable L (initLStarState alpha mat)) := by
    refine ⟨List.mem_cons_self, List.mem_cons_self, ?_, ?_⟩
    · intro s hs p hp
      rcases List.mem_singleton.mp hs with rfl
      have hlen : p.length = 0 := Nat.le_zero.mp (List.IsPrefix.length_le hp)
      rw [List.eq_nil_of_length_eq_zero hlen]
      exact List.mem_cons_self
    · intro e he q hq
      rcases List.mem_singleton.mp he with rfl
      have hlen : q.length = 0 := Nat.le_zero.mp (List.IsSuffix.length_le hq)
      rw [List.eq_nil_of_length_eq_zero hlen]
      exact List.mem_cons_self
  have hdist : distinctRows (idealTable L (initLStarState alpha mat)) = 1 := by
    unfold distinctRows distinctRowList idealTable initLStarState
    simp
  refine ⟨hvalid, ⟨hfill.1, hfill.2.1, hfill.2.2.1, hfill.2.2.2.1, hfill.2.2.2.2⟩,
    ?_, by omega, by simp [initLStarState], by simp [initLStarState]⟩
  dsimp only [initLStarState, idealTable] at hdist ⊢
  omega

private theorem lstarRepair_spec {α : Type} [DecidableEq α]
    (alpha : List α)
    (L : List α → Bool) (m n : Nat) (mat : MAT α)
    (hmq : ∀ w, mat.mq w = L w)
    (hceil : ∀ st : LStarState α, CacheInv alpha L st →
      distinctRows (idealTable L st) ≤ n) :
    ∀ (fuel : Nat) (st : LStarState α),
      LStarInv alpha L m n st →
      n ≤ distinctRows (idealTable L st) + fuel →
      let st1 := lstarRepair fuel alpha mat st
      LStarInv alpha L m n st1 ∧
      IsClosed alpha st1.toTable ∧
      IsConsistent alpha st1.toTable ∧
      distinctRows (idealTable L st) ≤ distinctRows (idealTable L st1) := by
  intro fuel
  induction fuel with
  | zero =>
      intro st hinv hfuel
      have hcov := hinv.2.1
      have hrow := toTable_rowSig_eq_ideal alpha L st hcov
      have hunc : findUnclosed alpha st.toTable = none := by
        cases hu : findUnclosed alpha st.toTable with
        | none => rfl
        | some sa =>
            exfalso
            rcases sa with ⟨s, a⟩
            have hs_spec := findUnclosed_some_spec alpha st.toTable hu
            have hnew_ideal : ∀ s' ∈ st.S,
                rowSig (idealTable L st) (s ++ [a]) ≠ rowSig (idealTable L st) s' := by
              intro s' hs' heq
              apply hs_spec.2.2 s' hs'
              rw [hrow.2 s hs_spec.1 a hs_spec.2.1, hrow.1 s' hs']
              exact heq
            let S' := (s ++ [a]) :: st.S
            let c' := fillTableCache alpha mat S' st.E st.cache
            let st' : LStarState α :=
              ⟨S', st.E, c', st.closeCount + 1, st.consCount, st.ceCount, st.eqCount⟩
            have hdom_old : ∀ p ∈ st.cache,
                (∃ s0 ∈ S', ∃ e0 ∈ st.E, p.1 = s0 ++ e0) ∨
                (∃ s0 ∈ S', ∃ a0 ∈ alpha, ∃ e0 ∈ st.E, p.1 = s0 ++ [a0] ++ e0) := by
              intro p hp
              rcases hcov.2.2.1 p hp with ⟨s0, hs0, e0, he0, hp_eq⟩ |
                  ⟨s0, hs0, a0, ha0, e0, he0, hp_eq⟩
              · exact Or.inl ⟨s0, List.mem_cons_of_mem _ hs0, e0, he0, hp_eq⟩
              · exact Or.inr ⟨s0, List.mem_cons_of_mem _ hs0, a0, ha0, e0, he0, hp_eq⟩
            have hfill := fillTableCache_preserves alpha L mat hmq S' st.E st.cache
              hcov.1 hcov.2.1 hdom_old
            have hcov' : CacheInv alpha L st' :=
              ⟨hfill.1, hfill.2.1, hfill.2.2.1, hfill.2.2.2.1, hfill.2.2.2.2⟩
            have hdist_eq := closeStep_increases_distinctRows (idealTable L st) s a hnew_ideal
            have hceil' := hceil st' hcov'
            have hle := hinv.2.2.2.1
            change distinctRows (idealTable L st') = distinctRows (idealTable L st) + 1 at hdist_eq
            omega
      have hinc : findInconsistent alpha st.toTable = none := by
        cases hi : findInconsistent alpha st.toTable with
        | none => rfl
        | some ssae =>
            exfalso
            rcases ssae with ⟨s₁, s₂, a, e⟩
            have hinc_spec := findInconsistent_some_spec alpha st.toTable hi
            have hrow_ideal : rowSig (idealTable L st) s₁ = rowSig (idealTable L st) s₂ := by
              rw [← hrow.1 s₁ hinc_spec.1, ← hrow.1 s₂ hinc_spec.2.1]
              exact hinc_spec.2.2.2.2.1
            have hdiff_ideal : L (s₁ ++ [a] ++ e) ≠ L (s₂ ++ [a] ++ e) := by
              obtain ⟨b1, hb1⟩ := hcov.2.2.2.2 s₁ hinc_spec.1 a hinc_spec.2.2.1 e
                hinc_spec.2.2.2.1
              obtain ⟨b2, hb2⟩ := hcov.2.2.2.2 s₂ hinc_spec.2.1 a hinc_spec.2.2.1 e
                hinc_spec.2.2.2.1
              have he1 : st.toTable.T (s₁ ++ [a] ++ e) = L (s₁ ++ [a] ++ e) :=
                cacheEval_eq_of_mem hcov.1 hcov.2.1 hb1
              have he2 : st.toTable.T (s₂ ++ [a] ++ e) = L (s₂ ++ [a] ++ e) :=
                cacheEval_eq_of_mem hcov.1 hcov.2.1 hb2
              rw [← he1, ← he2]
              exact hinc_spec.2.2.2.2.2
            let E' := (a :: e) :: st.E
            let c' := fillTableCache alpha mat st.S E' st.cache
            let st' : LStarState α :=
              ⟨st.S, E', c', st.closeCount, st.consCount + 1, st.ceCount, st.eqCount⟩
            have hdom_old : ∀ p ∈ st.cache,
                (∃ s0 ∈ st.S, ∃ e0 ∈ E', p.1 = s0 ++ e0) ∨
                (∃ s0 ∈ st.S, ∃ a0 ∈ alpha, ∃ e0 ∈ E', p.1 = s0 ++ [a0] ++ e0) := by
              intro p hp
              rcases hcov.2.2.1 p hp with ⟨s0, hs0, e0, he0, hp_eq⟩ |
                  ⟨s0, hs0, a0, ha0, e0, he0, hp_eq⟩
              · exact Or.inl ⟨s0, hs0, e0, List.mem_cons_of_mem _ he0, hp_eq⟩
              · exact Or.inr ⟨s0, hs0, a0, ha0, e0, List.mem_cons_of_mem _ he0, hp_eq⟩
            have hfill := fillTableCache_preserves alpha L mat hmq st.S E' st.cache
              hcov.1 hcov.2.1 hdom_old
            have hcov' : CacheInv alpha L st' :=
              ⟨hfill.1, hfill.2.1, hfill.2.2.1, hfill.2.2.2.1, hfill.2.2.2.2⟩
            have hdist_inc := consistentStep_increases_distinctRows (idealTable L st)
              hinc_spec.1 hinc_spec.2.1 hrow_ideal hdiff_ideal
            have hceil' := hceil st' hcov'
            change distinctRows (idealTable L st) + 1 ≤ distinctRows (idealTable L st')
              at hdist_inc
            omega
      refine ⟨hinv, (findUnclosed_none_iff alpha st.toTable).mp hunc,
        (findInconsistent_none_iff alpha st.toTable).mp hinc, le_rfl⟩
  | succ fuel ih =>
      intro st hinv hfuel
      unfold lstarRepair
      have hcov := hinv.2.1
      have hrow := toTable_rowSig_eq_ideal alpha L st hcov
      cases hunc : findUnclosed alpha st.toTable with
      | some sa =>
          rcases sa with ⟨s, a⟩
          have hs_spec := findUnclosed_some_spec alpha st.toTable hunc
          have hnew_ideal : ∀ s' ∈ st.S,
              rowSig (idealTable L st) (s ++ [a]) ≠ rowSig (idealTable L st) s' := by
            intro s' hs' heq
            apply hs_spec.2.2 s' hs'
            rw [hrow.2 s hs_spec.1 a hs_spec.2.1, hrow.1 s' hs']
            exact heq
          let S' := (s ++ [a]) :: st.S
          let c' := fillTableCache alpha mat S' st.E st.cache
          let st' : LStarState α :=
            ⟨S', st.E, c', st.closeCount + 1, st.consCount, st.ceCount, st.eqCount⟩
          have hdom_old : ∀ p ∈ st.cache,
              (∃ s0 ∈ S', ∃ e0 ∈ st.E, p.1 = s0 ++ e0) ∨
              (∃ s0 ∈ S', ∃ a0 ∈ alpha, ∃ e0 ∈ st.E, p.1 = s0 ++ [a0] ++ e0) := by
            intro p hp
            rcases hcov.2.2.1 p hp with ⟨s0, hs0, e0, he0, hp_eq⟩ |
                ⟨s0, hs0, a0, ha0, e0, he0, hp_eq⟩
            · exact Or.inl ⟨s0, List.mem_cons_of_mem _ hs0, e0, he0, hp_eq⟩
            · exact Or.inr ⟨s0, List.mem_cons_of_mem _ hs0, a0, ha0, e0, he0, hp_eq⟩
          have hfill := fillTableCache_preserves alpha L mat hmq S' st.E st.cache
            hcov.1 hcov.2.1 hdom_old
          have hvalid' : ValidTable (idealTable L st') :=
            closeStep_preserves_valid hinv.1 hs_spec.1
          have hdist_eq : distinctRows (idealTable L st') =
              distinctRows (idealTable L st) + 1 :=
            closeStep_increases_distinctRows (idealTable L st) s a hnew_ideal
          have hcov' : CacheInv alpha L st' :=
            ⟨hfill.1, hfill.2.1, hfill.2.2.1, hfill.2.2.2.1, hfill.2.2.2.2⟩
          have hceil' := hceil st' hcov'
          have hinv' : LStarInv alpha L m n st' := by
            refine ⟨hvalid', hcov', ?_, hceil', ?_, hinv.2.2.2.2.2⟩
            · have h1 := hinv.2.2.1
              change 1 + (st.closeCount + 1) + st.consCount ≤ distinctRows (idealTable L st')
              rw [hdist_eq]; omega
            · have h2 := hinv.2.2.2.2.1
              change ((s ++ [a]) :: st.S).length ≤ 1 + (st.closeCount + 1) + st.ceCount * m
              simp only [List.length_cons]
              omega
          have hrec := ih st' hinv' (by rw [hdist_eq]; omega)
          dsimp only at hrec ⊢
          rw [hunc]
          dsimp only
          refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
          exact Nat.le_trans
            (by omega : distinctRows (idealTable L st) ≤ distinctRows (idealTable L st'))
            hrec.2.2.2
      | none =>
          cases hinc : findInconsistent alpha st.toTable with
          | some ssae =>
              rcases ssae with ⟨s₁, s₂, a, e⟩
              have hinc_spec := findInconsistent_some_spec alpha st.toTable hinc
              have hrow_ideal : rowSig (idealTable L st) s₁ = rowSig (idealTable L st) s₂ := by
                rw [← hrow.1 s₁ hinc_spec.1, ← hrow.1 s₂ hinc_spec.2.1]
                exact hinc_spec.2.2.2.2.1
              have hdiff_ideal : L (s₁ ++ [a] ++ e) ≠ L (s₂ ++ [a] ++ e) := by
                obtain ⟨b1, hb1⟩ := hcov.2.2.2.2 s₁ hinc_spec.1 a hinc_spec.2.2.1 e
                  hinc_spec.2.2.2.1
                obtain ⟨b2, hb2⟩ := hcov.2.2.2.2 s₂ hinc_spec.2.1 a hinc_spec.2.2.1 e
                  hinc_spec.2.2.2.1
                have he1 : st.toTable.T (s₁ ++ [a] ++ e) = L (s₁ ++ [a] ++ e) :=
                  cacheEval_eq_of_mem hcov.1 hcov.2.1 hb1
                have he2 : st.toTable.T (s₂ ++ [a] ++ e) = L (s₂ ++ [a] ++ e) :=
                  cacheEval_eq_of_mem hcov.1 hcov.2.1 hb2
                rw [← he1, ← he2]
                exact hinc_spec.2.2.2.2.2
              let E' := (a :: e) :: st.E
              let c' := fillTableCache alpha mat st.S E' st.cache
              let st' : LStarState α :=
                ⟨st.S, E', c', st.closeCount, st.consCount + 1, st.ceCount, st.eqCount⟩
              have hdom_old : ∀ p ∈ st.cache,
                  (∃ s0 ∈ st.S, ∃ e0 ∈ E', p.1 = s0 ++ e0) ∨
                  (∃ s0 ∈ st.S, ∃ a0 ∈ alpha, ∃ e0 ∈ E', p.1 = s0 ++ [a0] ++ e0) := by
                intro p hp
                rcases hcov.2.2.1 p hp with ⟨s0, hs0, e0, he0, hp_eq⟩ |
                    ⟨s0, hs0, a0, ha0, e0, he0, hp_eq⟩
                · exact Or.inl ⟨s0, hs0, e0, List.mem_cons_of_mem _ he0, hp_eq⟩
                · exact Or.inr ⟨s0, hs0, a0, ha0, e0, List.mem_cons_of_mem _ he0, hp_eq⟩
              have hfill := fillTableCache_preserves alpha L mat hmq st.S E' st.cache
                hcov.1 hcov.2.1 hdom_old
              have hvalid' : ValidTable (idealTable L st') :=
                consistentStep_preserves_valid hinv.1 hinc_spec.2.2.2.1
              have hdist_inc : distinctRows (idealTable L st) + 1 ≤
                  distinctRows (idealTable L st') :=
                consistentStep_increases_distinctRows (idealTable L st)
                  hinc_spec.1 hinc_spec.2.1 hrow_ideal hdiff_ideal
              have hcov' : CacheInv alpha L st' :=
                ⟨hfill.1, hfill.2.1, hfill.2.2.1, hfill.2.2.2.1, hfill.2.2.2.2⟩
              have hceil' := hceil st' hcov'
              have hinv' : LStarInv alpha L m n st' := by
                refine ⟨hvalid', hcov', ?_, hceil', hinv.2.2.2.2.1, ?_⟩
                · have h1 := hinv.2.2.1
                  change 1 + st.closeCount + (st.consCount + 1) ≤ distinctRows (idealTable L st')
                  omega
                · have h2 := hinv.2.2.2.2.1
                  have h2' := hinv.2.2.2.2.2
                  change ((a :: e) :: st.E).length = 1 + (st.consCount + 1)
                  simp only [List.length_cons, h2']
                  omega
              have hrec := ih st' hinv' (by omega)
              dsimp only at hrec ⊢
              rw [hunc, hinc]
              dsimp only
              refine ⟨hrec.1, hrec.2.1, hrec.2.2.1, ?_⟩
              exact Nat.le_trans
                (by omega : distinctRows (idealTable L st) ≤ distinctRows (idealTable L st'))
                hrec.2.2.2
          | none =>
              dsimp only
              rw [hunc, hinc]
              dsimp only
              refine ⟨hinv, (findUnclosed_none_iff alpha st.toTable).mp hunc,
                (findInconsistent_none_iff alpha st.toTable).mp hinc, le_rfl⟩

private theorem tableToDFA_toTable_eval_eq_ideal {α : Type} [DecidableEq α]
    (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (L : List α → Bool) (st : LStarState α) (hCov : CacheInv alpha L st)
    (hValid : ValidTable (idealTable L st))
    (hpos1 : 0 < distinctRows st.toTable)
    (hpos2 : 0 < distinctRows (idealTable L st)) :
    ∀ w : List α,
      (tableToDFA st.toTable hpos1).eval w = (tableToDFA (idealTable L st) hpos2).eval w := by
  have hrow := toTable_rowSig_eq_ideal alpha L st hCov
  have hDRL : distinctRowList st.toTable = distinctRowList (idealTable L st) := by
    unfold distinctRowList
    congr 1
    exact List.map_congr_left hrow.1
  have hRep_eq : ∀ r : List Bool, rowRep st.toTable r = rowRep (idealTable L st) r := by
    intro r
    unfold rowRep
    have hfind : ∀ S0 : List (List α),
        (∀ s ∈ S0, rowSig st.toTable s = rowSig (idealTable L st) s) →
        S0.find? (fun s => rowSig st.toTable s == r) =
        S0.find? (fun s => rowSig (idealTable L st) s == r) := by
      intro S0 hS0
      induction S0 with
      | nil => rfl
      | cons x xs ih =>
          have hx : rowSig st.toTable x = rowSig (idealTable L st) x :=
            hS0 x List.mem_cons_self
          have ih' := ih (fun s hs => hS0 s (List.mem_cons_of_mem x hs))
          simp only [List.find?_cons, hx]
          cases rowSig (idealTable L st) x == r <;> simp [ih']
    change (st.S.find? (fun s => rowSig st.toTable s == r)).getD [] =
      (st.S.find? (fun s => rowSig (idealTable L st) s == r)).getD []
    rw [hfind st.S hrow.1]
  have hIdx_val : ∀ r : List Bool,
      (rowIndex st.toTable hpos1 r).val = (rowIndex (idealTable L st) hpos2 r).val := by
    intro r
    unfold rowIndex distinctRows
    simp only [hDRL]
    split_ifs <;> rfl
  have hrun_val : ∀ w : List α,
      ((tableToDFA st.toTable hpos1).run w).val =
      ((tableToDFA (idealTable L st) hpos2).run w).val := by
    intro w
    induction w using List.reverseRecOn with
    | nil =>
        dsimp only [AngDFA.run, AngDFA.runFrom, tableToDFA]
        have hnil : rowSig st.toTable [] = rowSig (idealTable L st) [] :=
          hrow.1 [] hValid.1
        rw [hnil]
        exact hIdx_val _
    | append_singleton u a ih =>
        rw [AngDFA.run_snoc, AngDFA.run_snoc]
        let i1 := (tableToDFA st.toTable hpos1).run u
        let i2 := (tableToDFA (idealTable L st) hpos2).run u
        change ((tableToDFA st.toTable hpos1).step i1 a).val =
          ((tableToDFA (idealTable L st) hpos2).step i2 a).val
        dsimp only [tableToDFA]
        have hi_eq : i1.val = i2.val := ih
        have hget : (distinctRowList st.toTable)[i1.val]'i1.isLt =
            (distinctRowList (idealTable L st))[i2.val]'i2.isLt := by
          simp only [hDRL]
          congr 1
        have hmem_drl : (distinctRowList (idealTable L st))[i2.val]'i2.isLt ∈
            distinctRowList (idealTable L st) :=
          List.getElem_mem i2.isLt
        have hs_mem : rowRep (idealTable L st)
            ((distinctRowList (idealTable L st))[i2.val]'i2.isLt) ∈ st.S :=
          (rowRep_spec (idealTable L st) hmem_drl).1
        rw [hget, hRep_eq, hrow.2 _ hs_mem a (halpha a)]
        exact hIdx_val _
  intro w
  let j1 := (tableToDFA st.toTable hpos1).run w
  let j2 := (tableToDFA (idealTable L st) hpos2).run w
  change (tableToDFA st.toTable hpos1).accept j1 =
    (tableToDFA (idealTable L st) hpos2).accept j2
  dsimp only [tableToDFA]
  have hj_eq : j1.val = j2.val := hrun_val w
  have hget : (distinctRowList st.toTable)[j1.val]'j1.isLt =
      (distinctRowList (idealTable L st))[j2.val]'j2.isLt := by
    simp only [hDRL]
    congr 1
  have hmem_drl : (distinctRowList (idealTable L st))[j2.val]'j2.isLt ∈
      distinctRowList (idealTable L st) :=
    List.getElem_mem j2.isLt
  have hs_mem : rowRep (idealTable L st)
      ((distinctRowList (idealTable L st))[j2.val]'j2.isLt) ∈ st.S :=
    (rowRep_spec (idealTable L st) hmem_drl).1
  rw [hget, hRep_eq]
  obtain ⟨b, hb⟩ := hCov.2.2.2.1 _ hs_mem [] hValid.2.1
  rw [List.append_nil] at hb
  exact cacheEval_eq_of_mem hCov.1 hCov.2.1 hb

private theorem nodup_length_le_of_mem_list {β : Type} [DecidableEq β]
    {xs ys : List β} (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
      obtain ⟨ha_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have ha_in : a ∈ ys := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ xs, x ∈ ys.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun h => ha_not (Eq.subst h hx))).mpr
          (hsub x (List.mem_cons_of_mem a hx))
      have hlen_erase : (ys.erase a).length + 1 = ys.length := by
        have h1 := List.length_erase_of_mem ha_in
        have h2 := List.length_pos_of_mem ha_in
        omega
      have hrec := ih hxs_nd hsub'
      simp only [List.length_cons]
      omega

private theorem cache_length_bound {α : Type} [DecidableEq α]
    (alpha : List α) (L : List α → Bool) (st : LStarState α) (hCov : CacheInv alpha L st) :
    st.cache.length ≤ (1 + alpha.length) * st.S.length * st.E.length := by
  let dom : List (List α) :=
    (st.S.flatMap fun s => st.E.map (fun e => s ++ e)) ++
    (st.S.flatMap fun s => alpha.flatMap fun a => st.E.map (fun e => s ++ [a] ++ e))
  have hsub : ∀ w ∈ st.cache.map Prod.fst, w ∈ dom := by
    intro w hw
    obtain ⟨p, hp_mem, hp_fst⟩ := List.mem_map.mp hw
    subst hp_fst
    rcases hCov.2.2.1 p hp_mem with ⟨s, hs, e, he, hp_eq⟩ |
        ⟨s, hs, a, ha, e, he, hp_eq⟩
    · refine List.mem_append_left _ (List.mem_flatMap.mpr ⟨s, hs, ?_⟩)
      exact List.mem_map.mpr ⟨e, he, hp_eq.symm⟩
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨s, hs, ?_⟩)
      exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨e, he, hp_eq.symm⟩⟩
  have hle := nodup_length_le_of_mem_list hCov.1 hsub
  have hdom_len : dom.length = (1 + alpha.length) * st.S.length * st.E.length := by
    have h1 : ∀ (l : List (List α)),
        (l.flatMap fun s => st.E.map (fun e => s ++ e)).length = l.length * st.E.length := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, List.length_append, Nat.succ_mul, Nat.add_comm]
    have h2 : ∀ (s : List α) (as : List α),
        (as.flatMap fun a => st.E.map (fun e => s ++ [a] ++ e)).length =
          as.length * st.E.length := by
      intro s as
      induction as with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, List.length_append, Nat.succ_mul, Nat.add_comm]
    have h3 : ∀ (l : List (List α)),
        (l.flatMap fun s => alpha.flatMap fun a => st.E.map (fun e => s ++ [a] ++ e)).length =
          l.length * (alpha.length * st.E.length) := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
          simp [List.flatMap_cons, List.length_append, Nat.succ_mul, Nat.add_comm]
    simp only [dom, List.length_append, h1 st.S, h3 st.S]
    rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.add_mul]
    simp [Nat.mul_assoc, Nat.mul_comm]
  rw [List.length_map] at hle
  omega

/-! ## Section 3: Main `L*` Exact Learning & Polynomial Query-Complexity Theorems -/

private theorem lstarLoop_spec {α : Type} [DecidableEq α]
    (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (L : List α → Bool) (m n : Nat) (mat : MAT α)
    (hmat : CorrectMAT L m mat)
    (hceil : ∀ st : LStarState α, CacheInv alpha L st →
      distinctRows (idealTable L st) ≤ n) :
    ∀ (eqFuel repairFuel : Nat) (st : LStarState α),
      LStarInv alpha L m n st →
      st.eqCount = st.ceCount →
      n ≤ distinctRows (idealTable L st) + repairFuel →
      1 + st.ceCount ≤ distinctRows (idealTable L (lstarRepair repairFuel alpha mat st)) →
      n + 1 ≤ distinctRows (idealTable L (lstarRepair repairFuel alpha mat st)) + eqFuel →
      ∃ res : LStarResult α,
        lstarLoop eqFuel repairFuel alpha mat st = some res ∧
        res.hyp.lang = L ∧
        res.stateCount = nerodeIndex L ∧
        res.stateCount ≤ n ∧
        res.finalState.ceCount ≤ nerodeIndex L - 1 ∧
        res.finalState.eqCount ≤ nerodeIndex L ∧
        res.finalState.eqCount ≤ n ∧
        res.finalState.cache.length ≤ (1 + alpha.length) * (n + (n - 1) * m) * n ∧
        res.finalState.cache.length ≤
          (1 + alpha.length) * (nerodeIndex L + (nerodeIndex L - 1) * m) * nerodeIndex L := by
  intro eqFuel
  induction eqFuel with
  | zero =>
      intro repairFuel st hinv _ hrep_fuel _ hfuel
      have hrep := lstarRepair_spec alpha L m n mat hmat.1 hceil repairFuel st hinv hrep_fuel
      have hle := hrep.1.2.2.2.1
      omega
  | succ eqFuel ih =>
      intro repairFuel st hinv heq_cnt hrep_fuel hce_le hfuel
      let st1 := lstarRepair repairFuel alpha mat st
      have hrep := lstarRepair_spec alpha L m n mat hmat.1 hceil repairFuel st hinv hrep_fuel
      have hinv1 : LStarInv alpha L m n st1 := hrep.1
      have hcl1 : IsClosed alpha st1.toTable := hrep.2.1
      have hcon1 : IsConsistent alpha st1.toTable := hrep.2.2.1
      have hpos1_ideal : 0 < distinctRows (idealTable L st1) :=
        distinctRows_pos_of_mem hinv1.1.1
      have hpos1 : 0 < distinctRows st1.toTable := by
        rw [distinctRows_toTable_eq_ideal alpha L st1 hinv1.2.1]
        exact hpos1_ideal
      have hvalid1_to : ValidTable st1.toTable := hinv1.1
      have hrepair_cnt : ∀ (rf : Nat) (s0 : LStarState α),
          (lstarRepair rf alpha mat s0).ceCount = s0.ceCount ∧
          (lstarRepair rf alpha mat s0).eqCount = s0.eqCount := by
        intro rf
        induction rf with
        | zero => intro s0; exact ⟨rfl, rfl⟩
        | succ rf ihf =>
            intro s0
            unfold lstarRepair
            dsimp only
            cases hu : findUnclosed alpha s0.toTable with
            | some sa => dsimp only; exact ihf _
            | none =>
                dsimp only
                cases hi : findInconsistent alpha s0.toTable with
                | some ssae => dsimp only; exact ihf _
                | none => exact ⟨rfl, rfl⟩
      have hce1 : st1.ceCount = st.ceCount := (hrepair_cnt repairFuel st).1
      have heq1 : st1.eqCount = st.eqCount := (hrepair_cnt repairFuel st).2
      let H := tableToDFA st1.toTable hpos1
      unfold lstarLoop
      have hpos1' : 0 < distinctRows (lstarRepair repairFuel alpha mat st).toTable := hpos1
      simp only [hpos1', ↓reduceDIte]
      have hH_eq : tableToDFA (lstarRepair repairFuel alpha mat st).toTable hpos1' = H := rfl
      rw [hH_eq]
      cases heq_res : mat.eq H with
      | none =>
          have hlang : H.lang = L := (hmat.2.1 H).mp heq_res
          have hmin := tableToDFA_minimal_for_self alpha halpha st1.toTable hvalid1_to hcl1 hcon1
            hpos1
          have hner_eq : distinctRows st1.toTable = nerodeIndex L := by
            rw [← hmin.2, hlang]
          have hner_ideal : distinctRows (idealTable L st1) = nerodeIndex L := by
            rw [← distinctRows_toTable_eq_ideal alpha L st1 hinv1.2.1, hner_eq]
          have hner_le_n : nerodeIndex L ≤ n := by
            rw [← hner_ideal]; exact hinv1.2.2.2.1
          have hce_bound : st1.ceCount ≤ nerodeIndex L - 1 := by
            have hce_st1 : 1 + st1.ceCount ≤ distinctRows (idealTable L st1) := by
              rw [hce1]; exact hce_le
            rw [← hner_ideal]; omega
          have heq_bound : st1.eqCount + 1 ≤ nerodeIndex L := by
            rw [heq1, heq_cnt, ← hce1]; omega
          have hS_bound : st1.S.length ≤ nerodeIndex L + (nerodeIndex L - 1) * m := by
            have hS1 := hinv1.2.2.2.2.1
            have hcc1 : st1.closeCount ≤ nerodeIndex L - 1 := by
              have := hinv1.2.2.1; rw [hner_ideal] at this; omega
            have hmul : st1.ceCount * m ≤ (nerodeIndex L - 1) * m :=
              Nat.mul_le_mul_right m hce_bound
            omega
          have hE_bound : st1.E.length ≤ nerodeIndex L := by
            have hE1 := hinv1.2.2.2.2.2
            have hcons1 : st1.consCount ≤ nerodeIndex L - 1 := by
              have := hinv1.2.2.1; rw [hner_ideal] at this; omega
            have hpos_ner : 1 ≤ nerodeIndex L := by rw [← hner_ideal]; exact hpos1_ideal
            omega
          have hcache_ner : st1.cache.length ≤
              (1 + alpha.length) * (nerodeIndex L + (nerodeIndex L - 1) * m) * nerodeIndex L := by
            have hc := cache_length_bound alpha L st1 hinv1.2.1
            have hmul1 : (1 + alpha.length) * st1.S.length ≤
                (1 + alpha.length) * (nerodeIndex L + (nerodeIndex L - 1) * m) :=
              Nat.mul_le_mul_left _ hS_bound
            have hmul2 := Nat.mul_le_mul hmul1 hE_bound
            exact hc.trans hmul2
          have hcache_n : st1.cache.length ≤ (1 + alpha.length) * (n + (n - 1) * m) * n := by
            have h1 : nerodeIndex L + (nerodeIndex L - 1) * m ≤ n + (n - 1) * m := by
              have hsub : nerodeIndex L - 1 ≤ n - 1 := by omega
              have hm : (nerodeIndex L - 1) * m ≤ (n - 1) * m := Nat.mul_le_mul_right m hsub
              omega
            have h2 : (1 + alpha.length) * (nerodeIndex L + (nerodeIndex L - 1) * m) ≤
                (1 + alpha.length) * (n + (n - 1) * m) := Nat.mul_le_mul_left _ h1
            exact hcache_ner.trans (Nat.mul_le_mul h2 hner_le_n)
          refine ⟨⟨distinctRows st1.toTable, H,
            ⟨st1.S, st1.E, st1.cache, st1.closeCount, st1.consCount, st1.ceCount, st1.eqCount + 1⟩⟩,
            rfl, hlang, hner_eq, hner_eq.le.trans hner_le_n, hce_bound, heq_bound,
            heq_bound.trans hner_le_n, hcache_n, hcache_ner⟩
      | some γ =>
          obtain ⟨hce_diff, hce_len⟩ := hmat.2.2 H heq_res
          let S' := addPrefixesList st1.S γ
          let c' := fillTableCache alpha mat S' st1.E st1.cache
          let st2 : LStarState α :=
            ⟨S', st1.E, c', st1.closeCount, st1.consCount, st1.ceCount + 1, st1.eqCount + 1⟩
          have hcov1 := hinv1.2.1
          have hmem_add : ∀ x ∈ st1.S, x ∈ S' := by
            intro x hx
            unfold S' addPrefixesList
            suffices hm : ∀ (ks : List Nat) (acc : List (List α)), x ∈ acc →
                x ∈ ks.foldl (fun acc0 i =>
                  let p := γ.take i; if acc0.contains p then acc0 else p :: acc0) acc from
              hm _ st1.S hx
            intro ks
            induction ks with
            | nil => intro acc hacc; exact hacc
            | cons k ks ihk =>
                intro acc hacc
                simp only [List.foldl_cons]
                apply ihk
                split_ifs
                · exact hacc
                · exact List.mem_cons_of_mem _ hacc
          have hdom_old : ∀ p ∈ st1.cache,
              (∃ s0 ∈ S', ∃ e0 ∈ st1.E, p.1 = s0 ++ e0) ∨
              (∃ s0 ∈ S', ∃ a0 ∈ alpha, ∃ e0 ∈ st1.E, p.1 = s0 ++ [a0] ++ e0) := by
            intro p hp
            rcases hcov1.2.2.1 p hp with ⟨s0, hs0, e0, he0, hp_eq⟩ |
                ⟨s0, hs0, a0, ha0, e0, he0, hp_eq⟩
            · exact Or.inl ⟨s0, hmem_add s0 hs0, e0, he0, hp_eq⟩
            · exact Or.inr ⟨s0, hmem_add s0 hs0, a0, ha0, e0, he0, hp_eq⟩
          have hfill := fillTableCache_preserves alpha L mat hmat.1 S' st1.E st1.cache
            hcov1.1 hcov1.2.1 hdom_old
          have hvalid2 : ValidTable (idealTable L st2) :=
            addCounterexample_preserves_valid hinv1.1 γ
          have hcov2 : CacheInv alpha L st2 :=
            ⟨hfill.1, hfill.2.1, hfill.2.2.1, hfill.2.2.2.1, hfill.2.2.2.2⟩
          have hceil2 := hceil st2 hcov2
          have hdist_mono2 : distinctRows (idealTable L st1) ≤ distinctRows (idealTable L st2) :=
            distinctRows_mono hmem_add (fun _ he => he) rfl
          have hS2_len : st2.S.length ≤ 1 + st2.closeCount + st2.ceCount * m := by
            have hadd := addPrefixesList_length_le st1.S γ hinv1.1.1
            have hS1 := hinv1.2.2.2.2.1
            have hce_mul : st1.ceCount * m + m = (st1.ceCount + 1) * m := by
              rw [Nat.add_mul, Nat.one_mul]
            change (addPrefixesList st1.S γ).length ≤
              1 + st1.closeCount + (st1.ceCount + 1) * m
            omega
          have hinv2 : LStarInv alpha L m n st2 :=
            ⟨hvalid2, hcov2, by
              have h1 := hinv1.2.2.1
              change 1 + st1.closeCount + st1.consCount ≤ distinctRows (idealTable L st2)
              omega,
              hceil2, hS2_len, hinv1.2.2.2.2.2⟩
          let st3 := lstarRepair repairFuel alpha mat st2
          have hrep2 := lstarRepair_spec alpha L m n mat hmat.1 hceil repairFuel st2 hinv2
            (by
              have hle1 : distinctRows (idealTable L st) ≤ distinctRows (idealTable L st1) :=
                hrep.2.2.2
              change n ≤ distinctRows (idealTable L st2) + repairFuel
              omega)
          have hrepair_sub : ∀ (rf : Nat) (sa sb : LStarState α),
              sb = lstarRepair rf alpha mat sa →
              (∀ x ∈ sa.S, x ∈ sb.S) ∧ (∀ e ∈ sa.E, e ∈ sb.E) := by
            intro rf
            induction rf with
            | zero =>
                intro sa sb hsb
                subst hsb
                exact ⟨fun _ hx => hx, fun _ he => he⟩
            | succ rf ihr =>
                intro sa sb hsb
                unfold lstarRepair at hsb
                dsimp only at hsb
                cases hu : findUnclosed alpha sa.toTable with
                | some p =>
                    rw [hu] at hsb
                    have hrec := ihr _ sb hsb
                    exact ⟨fun x hx => hrec.1 x (List.mem_cons_of_mem _ hx), hrec.2⟩
                | none =>
                    rw [hu] at hsb
                    cases hi : findInconsistent alpha sa.toTable with
                    | some q =>
                        rw [hi] at hsb
                        have hrec := ihr _ sb hsb
                        exact ⟨hrec.1, fun e he => hrec.2 e (List.mem_cons_of_mem _ he)⟩
                    | none =>
                        rw [hi] at hsb
                        subst hsb
                        exact ⟨fun _ hx => hx, fun _ he => he⟩
          have hsub23 := hrepair_sub repairFuel st2 st3 rfl
          have hS13 : ∀ s ∈ st1.S, s ∈ st3.S := fun s hs => hsub23.1 s (hmem_add s hs)
          have hPref13 : ∀ p : List α, p <+: γ → p ∈ st3.S := fun p hp =>
            hsub23.1 p (prefix_mem_addPrefixesList st1.S γ hp)
          have hE13 : ∀ e ∈ st1.E, e ∈ st3.E := hsub23.2
          have hcl1_ideal := ideal_isClosed_of_findUnclosed_none alpha L st1 hinv1.2.1
            (by rw [findUnclosed_none_iff]; exact hcl1)
          have hcon1_ideal := ideal_isConsistent_of_findInconsistent_none alpha L st1 hinv1.2.1
            (by rw [findInconsistent_none_iff]; exact hcon1)
          have hcon3_ideal := ideal_isConsistent_of_findInconsistent_none alpha L st3 hrep2.1.2.1
            (by rw [findInconsistent_none_iff]; exact hrep2.2.2.1)
          have hce_ideal : (tableToDFA (idealTable L st1) hpos1_ideal).eval γ ≠ L γ := by
            rw [← tableToDFA_toTable_eval_eq_ideal alpha halpha L st1 hinv1.2.1 hinv1.1
              hpos1 hpos1_ideal γ]
            exact hce_diff
          have hprogress := counterexample_increases_distinctRows alpha halpha
            (idealTable L st1) (idealTable L st3) L γ hinv1.1 hcl1_ideal hcon1_ideal
            hpos1_ideal rfl hce_ideal hS13 hPref13 hE13 (fun _ => rfl) hcon3_ideal
          have heq2 : st2.eqCount = st2.ceCount := by
            simp only [st2, heq1, hce1, heq_cnt]
          have hst1_eq : st1 = lstarRepair repairFuel alpha mat st := rfl
          rw [← hst1_eq] at hce_le hfuel
          have hce2_le : 1 + st2.ceCount ≤
              distinctRows (idealTable L (lstarRepair repairFuel alpha mat st2)) := by
            change 1 + (st1.ceCount + 1) ≤ distinctRows (idealTable L st3)
            rw [hce1]
            exact Nat.le_trans (by omega) hprogress
          have hrep_le2 : n ≤ distinctRows (idealTable L st2) + repairFuel := by
            have hle1 : distinctRows (idealTable L st) ≤ distinctRows (idealTable L st1) :=
              hrep.2.2.2
            omega
          have hfuel2 : n + 1 ≤
              distinctRows (idealTable L (lstarRepair repairFuel alpha mat st2)) + eqFuel := by
            change n + 1 ≤ distinctRows (idealTable L st3) + eqFuel
            omega
          exact ih repairFuel st2 hinv2 heq2 hrep_le2 hce2_le hfuel2

/-- **Flagship Theorem 1 (`angluin87_lstar_terminates_exact`):**
For ANY regular language `L : List α → Bool` recognized by an `n`-state DFA `M : AngDFA α Q`
over finite alphabet list `alpha`, `lstarLearn (Fintype.card Q) alpha mat` terminates in at
most `nerodeIndex L - 1` counterexamples (`≤ nerodeIndex L ≤ n` total `EQ` queries),
outputting a hypothesis DFA `res.hyp` that is exact (`res.hyp.lang = L`) and minimal
(`res.stateCount = nerodeIndex L ≤ Fintype.card Q`). -/
theorem angluin87_lstar_terminates_exact {α Q : Type} [DecidableEq α] [Fintype Q]
    (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (M : AngDFA α Q) {L : List α → Bool} (hM : M.lang = L)
    {m : Nat} {mat : MAT α} (hmat : CorrectMAT L m mat) :
    ∃ res : LStarResult α,
      lstarLearn (Fintype.card Q) alpha mat = some res ∧
      res.hyp.lang = L ∧
      res.stateCount = nerodeIndex L ∧
      res.stateCount ≤ Fintype.card Q ∧
      res.finalState.ceCount ≤ nerodeIndex L - 1 ∧
      res.finalState.eqCount ≤ nerodeIndex L ∧
      res.finalState.eqCount ≤ Fintype.card Q := by
  have hner := dfa_card_ge_nerodeIndex M hM
  have hn_pos : 1 ≤ Fintype.card Q := hner.2.1.trans hner.2.2
  have hceil : ∀ st : LStarState α, CacheInv alpha L st →
      distinctRows (idealTable L st) ≤ Fintype.card Q := by
    intro st _
    exact (distinctRows_le_nerodeIndex (idealTable L st) L (fun _ _ _ _ => rfl)).1 Q M hM
  let st0 := initLStarState alpha mat
  have hinv0 := initLStarState_inv alpha L m (Fintype.card Q) mat hmat.1 hn_pos
  have hrep0 := lstarRepair_spec alpha L m (Fintype.card Q) mat hmat.1 hceil (Fintype.card Q)
    st0 hinv0 (by omega)
  have hpos0 : 1 ≤ distinctRows (idealTable L (lstarRepair (Fintype.card Q) alpha mat st0)) :=
    distinctRows_pos_of_mem hrep0.1.1.1
  have hloop := lstarLoop_spec alpha halpha L m (Fintype.card Q) mat hmat hceil
    (Fintype.card Q) (Fintype.card Q) st0 hinv0 rfl (by omega) hpos0 (by omega)
  obtain ⟨res, hres, hlang, hcnt, hcnt_le, hce, heq_ner, heq_n, _, _⟩ := hloop
  exact ⟨res, hres, hlang, hcnt, hcnt_le, hce, heq_ner, heq_n⟩

/-- **Flagship Theorem 2 (`angluin87_lstar_poly_mq_bound`):**
Under the hypotheses of `angluin87_lstar_terminates_exact`, the total number of distinct
membership queries `res.finalState.cache.length` issued by `lstarLearn` satisfies the
explicit polynomial bounds `(1 + |Σ|) · (nerodeIndex L + (nerodeIndex L - 1) · m) · nerodeIndex L`,
`(1 + |Σ|) · (n + (n - 1) · m) · n`, and `(1 + |Σ|) · (m + 1) · n²` (`O(|Σ| · m · n²)`). -/
theorem angluin87_lstar_poly_mq_bound {α Q : Type} [DecidableEq α] [Fintype Q]
    (alpha : List α) (halpha : ∀ a : α, a ∈ alpha)
    (M : AngDFA α Q) {L : List α → Bool} (hM : M.lang = L)
    {m : Nat} {mat : MAT α} (hmat : CorrectMAT L m mat) :
    ∃ res : LStarResult α,
      lstarLearn (Fintype.card Q) alpha mat = some res ∧
      res.hyp.lang = L ∧
      res.finalState.cache.length ≤
        (1 + alpha.length) * (nerodeIndex L + (nerodeIndex L - 1) * m) * nerodeIndex L ∧
      res.finalState.cache.length ≤
        (1 + alpha.length) * (Fintype.card Q + (Fintype.card Q - 1) * m) * Fintype.card Q ∧
      res.finalState.cache.length ≤
        (1 + alpha.length) * (m + 1) * Fintype.card Q ^ 2 := by
  have hner := dfa_card_ge_nerodeIndex M hM
  have hn_pos : 1 ≤ Fintype.card Q := hner.2.1.trans hner.2.2
  have hceil : ∀ st : LStarState α, CacheInv alpha L st →
      distinctRows (idealTable L st) ≤ Fintype.card Q := by
    intro st _
    exact (distinctRows_le_nerodeIndex (idealTable L st) L (fun _ _ _ _ => rfl)).1 Q M hM
  let st0 := initLStarState alpha mat
  have hinv0 := initLStarState_inv alpha L m (Fintype.card Q) mat hmat.1 hn_pos
  have hrep0 := lstarRepair_spec alpha L m (Fintype.card Q) mat hmat.1 hceil (Fintype.card Q)
    st0 hinv0 (by omega)
  have hpos0 : 1 ≤ distinctRows (idealTable L (lstarRepair (Fintype.card Q) alpha mat st0)) :=
    distinctRows_pos_of_mem hrep0.1.1.1
  have hloop := lstarLoop_spec alpha halpha L m (Fintype.card Q) mat hmat hceil
    (Fintype.card Q) (Fintype.card Q) st0 hinv0 rfl (by omega) hpos0 (by omega)
  obtain ⟨res, hres, hlang, _, _, _, _, _, hcache_n, hcache_ner⟩ := hloop
  let n := Fintype.card Q
  have hquad : (1 + alpha.length) * (n + (n - 1) * m) * n ≤
      (1 + alpha.length) * (m + 1) * n ^ 2 := by
    have h1 : n + (n - 1) * m ≤ (m + 1) * n := by
      have hm : (n - 1) * m ≤ n * m := Nat.mul_le_mul_right m (Nat.sub_le n 1)
      calc
        n + (n - 1) * m ≤ n + n * m := Nat.add_le_add_left hm n
        _ = (1 + m) * n := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm n m]
        _ = (m + 1) * n := by rw [Nat.add_comm 1 m]
    have h2 : (1 + alpha.length) * (n + (n - 1) * m) ≤
        (1 + alpha.length) * ((m + 1) * n) := Nat.mul_le_mul_left _ h1
    have h3 : (1 + alpha.length) * (n + (n - 1) * m) * n ≤
        (1 + alpha.length) * ((m + 1) * n) * n := Nat.mul_le_mul_right n h2
    simpa only [Nat.mul_assoc, Nat.pow_two] using h3
  exact ⟨res, hres, hlang, hcache_ner, hcache_n, hcache_n.trans hquad⟩

/-! ## Section 4: Necessity of Both `MQ` and `EQ` (Exponential Lower Bounds) -/

/-- Exact enumeration of all `2 ^ n` binary words `List Bool` of length `n`. -/
def wordsOfLenBool : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      let prev := wordsOfLenBool n
      prev.map (false :: ·) ++ prev.map (true :: ·)

/-- `wordsOfLenBool n` has exact length `2 ^ n`. -/
theorem wordsOfLenBool_length (n : Nat) : (wordsOfLenBool n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [wordsOfLenBool, List.length_append, List.length_map, ih, Nat.pow_succ,
        Nat.mul_two]

/-- `wordsOfLenBool n` contains no duplicates. -/
theorem wordsOfLenBool_nodup (n : Nat) : (wordsOfLenBool n).Nodup := by
  induction n with
  | zero => simp [wordsOfLenBool]
  | succ n ih =>
      simp only [wordsOfLenBool]
      refine List.Nodup.append ?_ ?_ ?_
      · exact ih.map (fun _ _ h => List.cons.inj h |>.2)
      · exact ih.map (fun _ _ h => List.cons.inj h |>.2)
      · intro w hw1 hw2
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw1
        obtain ⟨v, _, hv⟩ := List.mem_map.mp hw2
        cases hv

/-- Membership in `wordsOfLenBool n` characterizes length-`n` Boolean words. -/
theorem mem_wordsOfLenBool_iff (n : Nat) (w : List Bool) :
    w ∈ wordsOfLenBool n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
      simp only [wordsOfLenBool, List.mem_singleton, List.length_eq_zero_iff]
  | succ n ih =>
      simp only [wordsOfLenBool, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
      · intro hlen
        cases w with
        | nil => simp at hlen
        | cons b u =>
            have hu : u.length = n := by simpa using hlen
            cases b
            · exact Or.inl ⟨u, (ih u).mpr hu, rfl⟩
            · exact Or.inr ⟨u, (ih u).mpr hu, rfl⟩

/-- Singleton language `L_w = {w}` as a Boolean predicate. -/
def singletonLang (w : List Bool) : List Bool → Bool :=
  fun x => decide (x = w)

/-- Explicit `(n + 2)`-state DFA recognizing the singleton language `{w}` (`|w| = n`). -/
def singletonDFA (w : List Bool) : AngDFA Bool (Fin (w.length + 2)) where
  start := ⟨0, Nat.zero_lt_succ _⟩
  step q a :=
    if hlt : q.val < w.length then
      if a == w[q.val] then ⟨q.val + 1, by omega⟩ else ⟨w.length + 1, by omega⟩
    else ⟨w.length + 1, by omega⟩
  accept q := q.val == w.length

private theorem singletonDFA_runFrom_sink (w z : List Bool) :
    (singletonDFA w).runFrom ⟨w.length + 1, by omega⟩ z = ⟨w.length + 1, by omega⟩ := by
  induction z with
  | nil => rfl
  | cons a z ih =>
      rw [AngDFA.runFrom_cons]
      have hstep : (singletonDFA w).step ⟨w.length + 1, by omega⟩ a =
          ⟨w.length + 1, by omega⟩ := by
        dsimp only [singletonDFA]
        simp only [show ¬(w.length + 1 < w.length) by omega, ↓reduceDIte]
      rw [hstep]
      exact ih

private theorem singletonDFA_runFrom_spec (w : List Bool) :
    ∀ (i : Nat) (hi : i ≤ w.length) (z : List Bool),
      ((singletonDFA w).runFrom ⟨i, by omega⟩ z).val = w.length ↔ z = w.drop i := by
  intro i hi z
  induction z generalizing i with
  | nil =>
      rw [AngDFA.runFrom_nil]
      constructor
      · intro h
        dsimp only at h
        subst h
        simp
      · intro h
        have hdrop : (w.drop i).length = 0 := by rw [← h]; rfl
        rw [List.length_drop] at hdrop
        dsimp only
        omega
  | cons a z ih =>
      rw [AngDFA.runFrom_cons]
      by_cases hlt : i < w.length
      · by_cases ha : a = w[i]
        · have hstep : (singletonDFA w).step ⟨i, by omega⟩ a = ⟨i + 1, by omega⟩ := by
            dsimp only [singletonDFA]
            simp only [hlt, ↓reduceDIte, ha, beq_self_eq_true, ↓reduceIte]
          rw [hstep, ih (i + 1) (by omega)]
          have hcons : w.drop i = w[i] :: w.drop (i + 1) := List.drop_eq_getElem_cons hlt
          rw [hcons, ha, List.cons.injEq]
          simp
        · have hstep : (singletonDFA w).step ⟨i, by omega⟩ a = ⟨w.length + 1, by omega⟩ := by
            dsimp only [singletonDFA]
            have hbeq : (a == w[i]) = false := beq_false_of_ne ha
            simp only [hlt, ↓reduceDIte, hbeq, Bool.false_eq_true, ↓reduceIte]
          rw [hstep, singletonDFA_runFrom_sink]
          constructor
          · intro heq; dsimp only at heq; omega
          · intro heq
            have hcons : w.drop i = w[i] :: w.drop (i + 1) := List.drop_eq_getElem_cons hlt
            rw [hcons] at heq
            cases heq
            exact absurd rfl ha
      · have hieq : i = w.length := by omega
        subst hieq
        have hstep : (singletonDFA w).step ⟨w.length, by omega⟩ a =
            ⟨w.length + 1, by omega⟩ := by
          dsimp only [singletonDFA]
          simp only [show ¬(w.length < w.length) by omega, ↓reduceDIte]
        rw [hstep, singletonDFA_runFrom_sink]
        constructor
        · intro heq; dsimp only at heq; omega
        · intro heq
          rw [List.drop_length] at heq
          cases heq

/-- `(singletonDFA w)` recognizes `singletonLang w` identically. -/
theorem singletonDFA_lang (w : List Bool) :
    (singletonDFA w).lang = singletonLang w := by
  funext z
  dsimp only [AngDFA.lang, AngDFA.eval, singletonDFA, singletonLang]
  have hiff := singletonDFA_runFrom_spec w 0 (Nat.zero_le _) z
  rw [List.drop_zero] at hiff
  change (((singletonDFA w).run z).val == w.length) = decide (z = w)
  by_cases hz : z = w
  · have hrun : ((singletonDFA w).run z).val = w.length := hiff.mpr hz
    rw [hrun, beq_self_eq_true, decide_eq_true hz]
  · have hne : ((singletonDFA w).run z).val ≠ w.length := fun h => hz (hiff.mp h)
    simp [hz, beq_false_of_ne hne]

/-- Constant-`false` `1`-state DFA recognizing the empty language `fun _ => false`. -/
def falseDFA : AngDFA Bool (Fin 1) where
  start := 0
  step _ _ := 0
  accept _ := false

/-- `falseDFA` accepts nothing (`falseDFA.lang = fun _ => false`). -/
theorem falseDFA_lang : falseDFA.lang = fun _ => false := by
  funext w
  dsimp only [AngDFA.lang, AngDFA.eval]
  rfl

/-- Adaptive deterministic `MQ`-only learner modeled as a finite decision tree querying
membership in `List Bool → Bool` and outputting a hypothesis predicate `List Bool → Bool`. -/
inductive MQOnlyLearner : Type
  | output (hyp : List Bool → Bool) : MQOnlyLearner
  | query (x : List Bool) (onFalse onTrue : MQOnlyLearner) : MQOnlyLearner

/-- Worst-case membership-query budget of an `MQOnlyLearner`. -/
def MQOnlyLearner.queryBound : MQOnlyLearner → Nat
  | .output _ => 0
  | .query _ f t => 1 + max f.queryBound t.queryBound

/-- Execute an `MQOnlyLearner` against oracle `L`, returning `(hypothesis, queriedWords)`. -/
def MQOnlyLearner.run (L : List Bool → Bool) : MQOnlyLearner → (List Bool → Bool) × List (List Bool)
  | .output hyp => (hyp, [])
  | .query x f t =>
      let res := if L x then t.run L else f.run L
      (res.1, x :: res.2)

private theorem mqOnly_queried_length_le (L : List Bool → Bool) (learner : MQOnlyLearner) :
    (learner.run L).2.length ≤ learner.queryBound := by
  induction learner with
  | output _ => simp [MQOnlyLearner.run, MQOnlyLearner.queryBound]
  | query x f t ihf iht =>
      simp only [MQOnlyLearner.run, MQOnlyLearner.queryBound, List.length_cons]
      split_ifs
      · omega
      · omega

private theorem mqOnly_run_congr {L₁ L₂ : List Bool → Bool} (learner : MQOnlyLearner)
    (hagree : ∀ x ∈ (learner.run L₁).2, L₁ x = L₂ x) :
    learner.run L₁ = learner.run L₂ := by
  induction learner with
  | output _ => rfl
  | query x f t ihf iht =>
      simp only [MQOnlyLearner.run]
      have hx : L₁ x = L₂ x := hagree x List.mem_cons_self
      cases hLx : L₁ x with
      | true =>
          have hLx2 : L₂ x = true := hx.symm.trans hLx
          have hsub : ∀ y ∈ (t.run L₁).2, L₁ y = L₂ y := fun y hy =>
            hagree y (List.mem_cons_of_mem x (by simp [hLx, hy]))
          have ht := iht hsub
          simp [hLx2, ht]
      | false =>
          have hLx2 : L₂ x = false := hx.symm.trans hLx
          have hsub : ∀ y ∈ (f.run L₁).2, L₁ y = L₂ y := fun y hy =>
            hagree y (List.mem_cons_of_mem x (by simp [hLx, hy]))
          have hf := ihf hsub
          simp [hLx2, hf]

/-- **Flagship Necessity of `EQ` (`angluin87_mq_only_impossible`):**
Using ONLY membership queries `MQ` (without `EQ`):
1. Any adaptive learner with `queryBound < 2 ^ n` fails on either the `1`-state empty
   language `falseDFA.lang` or some `(n + 2)`-state singleton language `singletonLang w`
   (`|w| = n`);
2. Any adaptive learner with `queryBound + 1 < 2 ^ n` fails strictly within the singleton
   language family `{ singletonLang w | w.length = n }`. -/
theorem angluin87_mq_only_impossible (n : Nat) (learner : MQOnlyLearner) :
    (learner.queryBound < 2 ^ n →
      ((learner.run falseDFA.lang).1 ≠ falseDFA.lang) ∨
      ∃ w : List Bool, w.length = n ∧
        (learner.run (singletonLang w)).1 ≠ singletonLang w) ∧
    (learner.queryBound + 1 < 2 ^ n →
      ∃ w : List Bool, w.length = n ∧
        (learner.run (singletonLang w)).1 ≠ singletonLang w) := by
  let L0 := falseDFA.lang
  let res0 := learner.run L0
  have hlen0 : res0.2.length ≤ learner.queryBound := mqOnly_queried_length_le L0 learner
  constructor
  · intro hlt
    by_cases heq0 : res0.1 = L0
    · right
      have hex : ∃ w ∈ wordsOfLenBool n, w ∉ res0.2 := by
        by_contra hnone
        have hsub : ∀ w ∈ wordsOfLenBool n, w ∈ res0.2 := fun w hw => by
          by_contra hnot; exact hnone ⟨w, hw, hnot⟩
        have hle := nodup_length_le_of_mem_list (wordsOfLenBool_nodup n) hsub
        rw [wordsOfLenBool_length] at hle
        omega
      obtain ⟨w, hw_mem, hw_not⟩ := hex
      have hw_len : w.length = n := (mem_wordsOfLenBool_iff n w).mp hw_mem
      have hagree : ∀ x ∈ res0.2, L0 x = singletonLang w x := by
        intro x hx
        have hne : x ≠ w := fun heq => hw_not (heq ▸ hx)
        simp [L0, falseDFA_lang, singletonLang, hne]
      have hrun_eq : learner.run L0 = learner.run (singletonLang w) :=
        mqOnly_run_congr learner hagree
      refine ⟨w, hw_len, fun hfail => ?_⟩
      have hval := congrFun hfail w
      change (learner.run (singletonLang w)).1 w = singletonLang w w at hval
      rw [← hrun_eq, heq0] at hval
      simp [L0, falseDFA_lang, singletonLang] at hval
    · exact Or.inl heq0
  · intro hlt2
    let rem := (wordsOfLenBool n).filter (fun w => !res0.2.contains w)
    have hrem_nd : rem.Nodup := (wordsOfLenBool_nodup n).filter _
    have hlen_split : (wordsOfLenBool n).length ≤ res0.2.length + rem.length := by
      have hsub : ∀ w ∈ wordsOfLenBool n, w ∈ res0.2 ++ rem := by
        intro w hw
        by_cases hc : res0.2.contains w
        · exact List.mem_append_left _ (List.contains_iff_mem.mp hc)
        · have hnot_mem : w ∉ res0.2 := fun hm => hc (List.contains_iff_mem.mpr hm)
          exact List.mem_append_right _ (List.mem_filter.mpr ⟨hw, by simp [hnot_mem]⟩)
      have hle := nodup_length_le_of_mem_list (wordsOfLenBool_nodup n) hsub
      rw [List.length_append] at hle
      exact hle
    have hrem_ge : 2 ≤ rem.length := by
      rw [wordsOfLenBool_length] at hlen_split
      omega
    match hrem : rem with
    | [] => simp at hrem_ge
    | [_] => simp at hrem_ge
    | w₁ :: w₂ :: rest =>
        have hnd12 : w₁ ≠ w₂ :=
          fun h => (List.nodup_cons.mp hrem_nd).1 (h ▸ List.mem_cons_self)
        have hw1_mem : w₁ ∈ wordsOfLenBool n :=
          (List.mem_filter.mp (hrem ▸ List.mem_cons_self)).1
        have hw2_mem : w₂ ∈ wordsOfLenBool n :=
          (List.mem_filter.mp (hrem ▸ List.mem_cons_of_mem _ List.mem_cons_self)).1
        have hw1_not : w₁ ∉ res0.2 := by
          have hp := (List.mem_filter.mp (hrem ▸ List.mem_cons_self)).2
          intro hc
          have hct : res0.2.contains w₁ = true := List.contains_iff_mem.mpr hc
          rw [hct] at hp
          simp at hp
        have hw2_not : w₂ ∉ res0.2 := by
          have hp := (List.mem_filter.mp (hrem ▸ List.mem_cons_of_mem _ List.mem_cons_self)).2
          intro hc
          have hct : res0.2.contains w₂ = true := List.contains_iff_mem.mpr hc
          rw [hct] at hp
          simp at hp
        have hrun1 : learner.run L0 = learner.run (singletonLang w₁) :=
          mqOnly_run_congr learner fun x hx => by
            have hne : x ≠ w₁ := fun h => hw1_not (h ▸ hx)
            simp [L0, falseDFA_lang, singletonLang, hne]
        have hrun2 : learner.run L0 = learner.run (singletonLang w₂) :=
          mqOnly_run_congr learner fun x hx => by
            have hne : x ≠ w₂ := fun h => hw2_not (h ▸ hx)
            simp [L0, falseDFA_lang, singletonLang, hne]
        by_cases hres_w1 : res0.1 w₁ = true
        · refine ⟨w₂, (mem_wordsOfLenBool_iff n w₂).mp hw2_mem, fun hfail => ?_⟩
          have hval := congrFun hfail w₁
          change (learner.run (singletonLang w₂)).1 w₁ = singletonLang w₂ w₁ at hval
          rw [← hrun2] at hval
          change res0.1 w₁ = singletonLang w₂ w₁ at hval
          rw [hres_w1] at hval
          simp [singletonLang, hnd12] at hval
        · refine ⟨w₁, (mem_wordsOfLenBool_iff n w₁).mp hw1_mem, fun hfail => ?_⟩
          have hval := congrFun hfail w₁
          change (learner.run (singletonLang w₁)).1 w₁ = singletonLang w₁ w₁ at hval
          rw [← hrun1] at hval
          change res0.1 w₁ = singletonLang w₁ w₁ at hval
          simp [singletonLang] at hval
          exact hres_w1 hval

/-- Adaptive deterministic `EQ`-only learner querying finite-state DFA hypotheses. -/
inductive EQOnlyLearner (α : Type) : Type
  | output (k : Nat) (hyp : AngDFA α (Fin k)) : EQOnlyLearner α
  | query (k : Nat) (hyp : AngDFA α (Fin k))
      (onDone : EQOnlyLearner α) (onCE : List α → EQOnlyLearner α) : EQOnlyLearner α

/-- Budget predicate: `learner.WithinBudget B` holds iff every adaptive branch makes
at most `B` equivalence queries. -/
def EQOnlyLearner.WithinBudget {α : Type} : Nat → EQOnlyLearner α → Prop
  | _, .output _ _ => True
  | 0, .query _ _ _ _ => False
  | B + 1, .query _ _ d c => WithinBudget B d ∧ ∀ γ, WithinBudget B (c γ)

/-- Proper / nonempty-DFA hypothesis predicate: every queried hypothesis `hyp` accepts at
least one string (true in particular for every proper singleton DFA `singletonDFA u`). -/
def EQOnlyLearner.AllNonEmpty {α : Type} : EQOnlyLearner α → Prop
  | .output _ _ => True
  | .query _ hyp d c => (∃ x, hyp.eval x = true) ∧ AllNonEmpty d ∧ ∀ γ, AllNonEmpty (c γ)

/-- Proper singleton `EQ`-only learner: every queried DFA recognizes some `n`-bit singleton
language `singletonLang u`. -/
def EQOnlyLearner.ProperSingleton (n : Nat) : EQOnlyLearner Bool → Prop
  | .output _ _ => True
  | .query _ hyp d c =>
      (∃ u : List Bool, u.length = n ∧ hyp.lang = singletonLang u) ∧
      ProperSingleton n d ∧ ∀ γ, ProperSingleton n (c γ)

/-- Every proper singleton `EQ`-only learner satisfies `AllNonEmpty`. -/
theorem properSingleton_imp_allNonEmpty {n : Nat} {learner : EQOnlyLearner Bool}
    (hprop : learner.ProperSingleton n) : learner.AllNonEmpty := by
  induction learner with
  | output _ _ => trivial
  | query k hyp d c ihd ihc =>
      obtain ⟨⟨u, _, hu⟩, hd, hc⟩ := hprop
      refine ⟨⟨u, ?_⟩, ihd hd, fun γ => ihc γ (hc γ)⟩
      change hyp.lang u = true
      rw [hu]
      simp [singletonLang]

/-- Execute an `EQOnlyLearner` against equivalence oracle `eq`. -/
def EQOnlyLearner.evalOracle {α : Type}
    (eq : ∀ {k : Nat}, AngDFA α (Fin k) → Option (List α)) :
    EQOnlyLearner α → Σ k : Nat, AngDFA α (Fin k)
  | .output k hyp => ⟨k, hyp⟩
  | .query _ hyp d c =>
      match eq hyp with
      | none => d.evalOracle eq
      | some γ => (c γ).evalOracle eq

/-- Soundness predicate for a standalone `EQ` oracle relative to target language `L`. -/
def SoundEQ {α : Type} (L : List α → Bool)
    (eq : ∀ {k : Nat}, AngDFA α (Fin k) → Option (List α)) : Prop :=
  (∀ {k : Nat} (H : AngDFA α (Fin k)), eq H = none ↔ H.lang = L) ∧
  (∀ {k : Nat} (H : AngDFA α (Fin k)) {γ : List α}, eq H = some γ → H.eval γ ≠ L γ)

private abbrev EQKey := Σ k : Nat, AngDFA Bool (Fin k)

private abbrev EQEntry := Σ k : Nat, AngDFA Bool (Fin k) × List Bool

private def eqEntryKey (e : EQEntry) : EQKey := ⟨e.1, e.2.1⟩

private theorem eqOnly_leaf (k : Nat) (hyp : AngDFA Bool (Fin k))
    (cands : List (List Bool)) (hist : List EQEntry)
    (hCnd : cands.Nodup) (hLen : 1 < cands.length)
    (hHnd : (hist.map eqEntryKey).Nodup)
    (hHspec : ∀ e ∈ hist, e.2.1.eval e.2.2 = true ∧ e.2.2 ∉ cands) :
    ∃ (w : List Bool) (histF : List EQEntry),
      w ∈ cands ∧
      (∀ x ∈ hist, x ∈ histF) ∧
      (histF.map eqEntryKey).Nodup ∧
      (∀ e ∈ histF, e.2.1.eval e.2.2 = true ∧ e.2.2 ≠ w) ∧
      ∀ (eq : ∀ {m : Nat}, AngDFA Bool (Fin m) → Option (List Bool)),
        (∀ e ∈ histF, eq e.2.1 = some e.2.2) →
        ((EQOnlyLearner.output k hyp).evalOracle eq).2.lang ≠ singletonLang w := by
  match hcm : cands with
  | [] => simp at hLen
  | [_] => simp at hLen
  | w₁ :: w₂ :: rest =>
      have hne12 : w₁ ≠ w₂ :=
        fun h => (List.nodup_cons.mp hCnd).1 (h ▸ List.mem_cons_self)
      let w := if hyp.eval w₁ then w₂ else w₁
      have hw_mem : w ∈ w₁ :: w₂ :: rest := by
        dsimp only [w]
        split_ifs
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self
      refine ⟨w, hist, hw_mem, fun _ hx => hx, hHnd, fun e he => ?_, fun eq _ hlang => ?_⟩
      · have hs := hHspec e he
        exact ⟨hs.1, fun heq => hs.2 (heq ▸ hw_mem)⟩
      · have hval := congrFun hlang w₁
        change hyp.eval w₁ = singletonLang w w₁ at hval
        dsimp only [w] at hval
        split_ifs at hval with h1
        · rw [h1] at hval
          simp [singletonLang, hne12] at hval
        · simp [singletonLang] at hval
          exact h1 hval

private theorem nodup_not_mem_erase {β : Type} [BEq β] [LawfulBEq β] :
    ∀ {l : List β} {u : β}, l.Nodup → u ∉ l.erase u
  | [], _, _ => List.not_mem_nil
  | x :: xs, u, hnd => by
      obtain ⟨hx_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      cases hxu : (x == u) with
      | true =>
          have heq : x = u := beq_iff_eq.mp hxu
          subst heq
          simp only [List.erase_cons, beq_self_eq_true, ↓reduceIte]
          exact hx_not
      | false =>
          have hne : x ≠ u := fun h => by subst h; simp at hxu
          simp only [List.erase_cons, hxu, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          rintro (rfl | hm)
          · exact hne rfl
          · exact nodup_not_mem_erase hxs_nd hm

private theorem eqOnly_adversary_ind :
    ∀ (B : Nat) (learner : EQOnlyLearner Bool)
      (cands : List (List Bool)) (hist : List EQEntry),
      learner.WithinBudget B →
      learner.AllNonEmpty →
      cands.Nodup →
      B + 1 < cands.length →
      (hist.map eqEntryKey).Nodup →
      (∀ e ∈ hist, e.2.1.eval e.2.2 = true ∧ e.2.2 ∉ cands) →
      ∃ (w : List Bool) (histF : List EQEntry),
        w ∈ cands ∧
        (∀ x ∈ hist, x ∈ histF) ∧
        (histF.map eqEntryKey).Nodup ∧
        (∀ e ∈ histF, e.2.1.eval e.2.2 = true ∧ e.2.2 ≠ w) ∧
        ∀ (eq : ∀ {k : Nat}, AngDFA Bool (Fin k) → Option (List Bool)),
          (∀ e ∈ histF, eq e.2.1 = some e.2.2) →
          (learner.evalOracle eq).2.lang ≠ singletonLang w := by
  classical
  intro B
  induction B with
  | zero =>
      intro learner cands hist hBud _ hCnd hLen hHnd hHspec
      cases learner with
      | output k hyp => exact eqOnly_leaf k hyp cands hist hCnd hLen hHnd hHspec
      | query _ _ _ _ => cases hBud
  | succ B ih =>
      intro learner cands hist hBud hNE hCnd hLen hHnd hHspec
      cases learner with
      | output k hyp => exact eqOnly_leaf k hyp cands hist hCnd (by omega) hHnd hHspec
      | query k hyp onDone onCE =>
          rcases hBud with ⟨_, hBudC⟩
          rcases hNE with ⟨⟨x0, hx0⟩, _, hNEC⟩
          let key : EQKey := ⟨k, hyp⟩
          cases hf : hist.find? (fun e => decide (eqEntryKey e = key)) with
          | some e =>
              have he_mem := List.mem_of_find?_eq_some hf
              have he_pred : eqEntryKey e = key :=
                of_decide_eq_true (List.find?_some (p := fun z => decide (eqEntryKey z = key)) hf)
              rcases e with ⟨ek, eH, eγ⟩
              dsimp only [eqEntryKey] at he_pred
              have hsig : (⟨ek, eH⟩ : EQKey) = ⟨k, hyp⟩ := he_pred
              cases hsig
              obtain ⟨w, histF, hw_mem, hsubF, hFnd, hFspec, hFail⟩ :=
                ih (onCE eγ) cands hist (hBudC eγ) (hNEC eγ) hCnd (by omega) hHnd hHspec
              refine ⟨w, histF, hw_mem, hsubF, hFnd, hFspec, fun eq heq => ?_⟩
              have heq_hyp : eq hyp = some eγ := heq ⟨k, hyp, eγ⟩ (hsubF _ he_mem)
              rw [EQOnlyLearner.evalOracle, heq_hyp]
              exact hFail eq heq
          | none =>
              have hkey_not : key ∉ hist.map eqEntryKey := by
                intro hm
                obtain ⟨z, hz_mem, hz_eq⟩ := List.mem_map.mp hm
                have hall := List.find?_eq_none.mp hf z hz_mem
                exact hall (decide_eq_true hz_eq)
              cases hfc : cands.find? hyp.eval with
              | none =>
                  have hx0_not : x0 ∉ cands := fun hm =>
                    List.find?_eq_none.mp hfc x0 hm hx0
                  let entry : EQEntry := ⟨k, hyp, x0⟩
                  have hnd' : ((entry :: hist).map eqEntryKey).Nodup := by
                    simp only [List.map_cons, List.nodup_cons]
                    exact ⟨hkey_not, hHnd⟩
                  have hspec' : ∀ e ∈ entry :: hist, e.2.1.eval e.2.2 = true ∧ e.2.2 ∉ cands := by
                    intro e he
                    rcases List.mem_cons.mp he with rfl | he'
                    · exact ⟨hx0, hx0_not⟩
                    · exact hHspec e he'
                  obtain ⟨w, histF, hw_mem, hsubF, hFnd, hFspec, hFail⟩ :=
                    ih (onCE x0) cands (entry :: hist) (hBudC x0) (hNEC x0)
                      hCnd (by omega) hnd' hspec'
                  refine ⟨w, histF, hw_mem, fun z hz => hsubF z (List.mem_cons_of_mem _ hz),
                    hFnd, hFspec, fun eq heq => ?_⟩
                  have heq_hyp : eq hyp = some x0 :=
                    heq entry (hsubF entry List.mem_cons_self)
                  rw [EQOnlyLearner.evalOracle, heq_hyp]
                  exact hFail eq heq
              | some u =>
                  have hu_mem := List.mem_of_find?_eq_some hfc
                  have hu_ev : hyp.eval u = true :=
                    List.find?_some (p := hyp.eval) hfc
                  let cands' := cands.erase u
                  have hCnd' : cands'.Nodup := hCnd.erase u
                  have hu_not' : u ∉ cands' := by
                    change u ∉ cands.erase u
                    exact nodup_not_mem_erase (u := u) hCnd
                  have hlen_er : cands'.length + 1 = cands.length := by
                    have h1 := List.length_erase_of_mem hu_mem
                    have h2 := List.length_pos_of_mem hu_mem
                    dsimp only [cands']
                    omega
                  let entry : EQEntry := ⟨k, hyp, u⟩
                  have hnd' : ((entry :: hist).map eqEntryKey).Nodup := by
                    simp only [List.map_cons, List.nodup_cons]
                    exact ⟨hkey_not, hHnd⟩
                  have hspec' : ∀ e ∈ entry :: hist, e.2.1.eval e.2.2 = true ∧ e.2.2 ∉ cands' := by
                    intro e he
                    rcases List.mem_cons.mp he with rfl | he'
                    · exact ⟨hu_ev, hu_not'⟩
                    · have hs := hHspec e he'
                      exact ⟨hs.1, fun hm => hs.2 (List.mem_of_mem_erase hm)⟩
                  obtain ⟨w, histF, hw_mem, hsubF, hFnd, hFspec, hFail⟩ :=
                    ih (onCE u) cands' (entry :: hist) (hBudC u) (hNEC u)
                      hCnd' (by omega) hnd' hspec'
                  refine ⟨w, histF, List.mem_of_mem_erase hw_mem,
                    fun z hz => hsubF z (List.mem_cons_of_mem _ hz),
                    hFnd, hFspec, fun eq heq => ?_⟩
                  have heq_hyp : eq hyp = some u :=
                    heq entry (hsubF entry List.mem_cons_self)
                  rw [EQOnlyLearner.evalOracle, heq_hyp]
                  exact hFail eq heq

/-- **Flagship Necessity of `MQ` (`angluin87_eq_only_impossible`):**
Using ONLY proper singleton (or nonempty) DFA equivalence queries `EQ` without `MQ`,
any adaptive learner making `B < 2 ^ n - 1` queries (i.e., `B + 1 < 2 ^ n`) can be
forced by a sound equivalence oracle `eq` (`SoundEQ (singletonLang w) eq`) to fail on
some `n`-bit singleton language `singletonLang w` (`|w| = n`, `(n + 2)`-state DFA). -/
theorem angluin87_eq_only_impossible (n B : Nat) (learner : EQOnlyLearner Bool)
    (hBud : learner.WithinBudget B) (hNE : learner.AllNonEmpty)
    (hlt : B + 1 < 2 ^ n) :
    ∃ (w : List Bool) (eq : ∀ {k : Nat}, AngDFA Bool (Fin k) → Option (List Bool)),
      w.length = n ∧ SoundEQ (singletonLang w) eq ∧
      (learner.evalOracle eq).2.lang ≠ singletonLang w := by
  classical
  have hlen : B + 1 < (wordsOfLenBool n).length := by
    rw [wordsOfLenBool_length]; exact hlt
  obtain ⟨w, histF, hw_mem, _, hFnd, hFspec, hFail⟩ :=
    eqOnly_adversary_ind B learner (wordsOfLenBool n) [] hBud hNE
      (wordsOfLenBool_nodup n) hlen List.nodup_nil (fun _ h => by cases h)
  let eq : ∀ {k : Nat}, AngDFA Bool (Fin k) → Option (List Bool) := fun {k} H =>
    match histF.find? (fun e => decide (eqEntryKey e = (⟨k, H⟩ : EQKey))) with
    | some e => some e.2.2
    | none => dfaEquivCheck [false, true] H (singletonDFA w)
  have heq_hist : ∀ e ∈ histF, eq e.2.1 = some e.2.2 := by
    intro e he
    dsimp only [eq]
    have hf : histF.find? (fun z => decide (eqEntryKey z = eqEntryKey e)) = some e := by
      suffices h : ∀ (l : List EQEntry), (l.map eqEntryKey).Nodup → ∀ e0 ∈ l,
          l.find? (fun z => decide (eqEntryKey z = eqEntryKey e0)) = some e0 from
        h histF hFnd e he
      intro l hl e0 he0
      induction l with
      | nil => cases he0
      | cons x xs ih =>
          simp only [List.map_cons, List.nodup_cons] at hl
          simp only [List.find?_cons]
          rcases List.mem_cons.mp he0 with rfl | he0'
          · simp
          · have hne : eqEntryKey x ≠ eqEntryKey e0 := fun h =>
              hl.1 (h ▸ List.mem_map.mpr ⟨e0, he0', rfl⟩)
            have hdec : decide (eqEntryKey x = eqEntryKey e0) = false := decide_eq_false hne
            rw [hdec]
            exact ih hl.2 he0'
    change (match histF.find? (fun z => decide (eqEntryKey z = eqEntryKey e)) with
      | some e => some e.2.2 | none => dfaEquivCheck [false, true] e.2.1 (singletonDFA w)) =
      some e.2.2
    rw [hf]
  have hSound : SoundEQ (singletonLang w) eq := by
    have halpha : ∀ a : Bool, a ∈ [false, true] := by intro a; cases a <;> decide
    constructor
    · intro k H
      dsimp only [eq]
      cases hf : histF.find? (fun e => decide (eqEntryKey e = (⟨k, H⟩ : EQKey))) with
      | some e =>
          have he_mem := List.mem_of_find?_eq_some hf
          have he_pred : eqEntryKey e = (⟨k, H⟩ : EQKey) :=
            of_decide_eq_true (List.find?_some
              (p := fun z => decide (eqEntryKey z = (⟨k, H⟩ : EQKey))) hf)
          rcases e with ⟨ek, eH, eγ⟩
          dsimp only [eqEntryKey] at he_pred
          cases he_pred
          have hs := hFspec ⟨k, H, eγ⟩ he_mem
          constructor
          · intro h0
            exact absurd h0 (by simp)
          · intro hlang
            exfalso
            have hval := congrFun hlang eγ
            change H.eval eγ = singletonLang w eγ at hval
            rw [hs.1] at hval
            simp only [singletonLang] at hval
            have heqw : eγ = w := of_decide_eq_true hval.symm
            exact hs.2 heqw
      | none =>
          rw [dfaEquivCheck_none_iff [false, true] halpha H (singletonDFA w), singletonDFA_lang]
    · intro k H γ hsome
      dsimp only [eq] at hsome
      cases hf : histF.find? (fun e => decide (eqEntryKey e = (⟨k, H⟩ : EQKey))) with
      | some e =>
          rw [hf] at hsome
          cases hsome
          have he_mem := List.mem_of_find?_eq_some hf
          have he_pred : eqEntryKey e = (⟨k, H⟩ : EQKey) :=
            of_decide_eq_true (List.find?_some
              (p := fun z => decide (eqEntryKey z = (⟨k, H⟩ : EQKey))) hf)
          rcases e with ⟨ek, eH, eγ⟩
          dsimp only [eqEntryKey] at he_pred
          cases he_pred
          have hs := hFspec ⟨k, H, eγ⟩ he_mem
          rw [hs.1]
          simp only [singletonLang]
          intro hdec
          exact hs.2 (of_decide_eq_true hdec.symm)
      | none =>
          rw [hf] at hsome
          have hne := dfaEquivCheck_some_spec [false, true] H (singletonDFA w) hsome
          change H.eval γ ≠ singletonLang w γ
          rw [← singletonDFA_lang w]
          exact hne
  exact ⟨w, eq, (mem_wordsOfLenBool_iff n w).mp hw_mem, hSound, hFail eq heq_hist⟩

/-- Contrast lemma showing why properness is essential in `angluin87_eq_only_impossible`:
allowing a single non-proper `EQ(falseDFA)` query immediately learns ANY singleton
language `singletonLang w` in `1` equivalence query. -/
theorem angluin87_nonproper_eq_one_query :
    let learner : EQOnlyLearner Bool :=
      EQOnlyLearner.query 1 falseDFA (EQOnlyLearner.output 1 falseDFA)
        (fun γ => EQOnlyLearner.output (γ.length + 2) (singletonDFA γ))
    learner.WithinBudget 1 ∧
    ∀ (w : List Bool) (eq : ∀ {k : Nat}, AngDFA Bool (Fin k) → Option (List Bool)),
      SoundEQ (singletonLang w) eq →
      (learner.evalOracle eq).2.lang = singletonLang w := by
  intro learner
  refine ⟨⟨trivial, fun _ => trivial⟩, fun w eq hSound => ?_⟩
  dsimp only [learner]
  rw [EQOnlyLearner.evalOracle]
  cases hf : eq falseDFA with
  | none =>
      exfalso
      have hlang := (hSound.1 falseDFA).mp hf
      have hw := congrFun hlang w
      simp [falseDFA_lang, singletonLang] at hw
  | some γ =>
      rw [EQOnlyLearner.evalOracle]
      have hdiff := hSound.2 falseDFA hf
      rw [show falseDFA.eval γ = false from rfl] at hdiff
      have hγ : γ = w := by
        by_contra hne
        apply hdiff
        simp [singletonLang, hne]
      subst hγ
      exact singletonDFA_lang γ

/-! ## Section 5: Concrete Verified `L*` Execution Traces (`EVEN_ONES`, `DIV3_BINARY`, `CONTAINS_01`) -/

/-- `EVEN_ONES`: binary words containing an even number of `true` (`'1'`) symbols. -/
def evenOnesLang (w : List Bool) : Bool :=
  (w.count true) % 2 == 0

/-- Minimal `2`-state DFA recognizing `EVEN_ONES`. -/
def evenOnesDFA : AngDFA Bool (Fin 2) where
  start := 0
  step q a := if a then ⟨1 - q.val, by omega⟩ else q
  accept q := q.val == 0

private theorem evenOnesDFA_runFrom_val (q : Fin 2) (w : List Bool) :
    (evenOnesDFA.runFrom q w).val = (q.val + w.count true) % 2 := by
  induction w generalizing q with
  | nil => simp [AngDFA.runFrom_nil]; omega
  | cons a w ih =>
      rw [AngDFA.runFrom_cons]
      cases a
      · have hstep : evenOnesDFA.step q false = q := rfl
        rw [hstep, ih q]
        simp
      · have hstep : evenOnesDFA.step q true = ⟨1 - q.val, by omega⟩ := rfl
        rw [hstep, ih ⟨1 - q.val, by omega⟩]
        rcases q with ⟨qv, hq⟩
        simp only [List.count_cons, beq_self_eq_true, ↓reduceIte]
        match qv with
        | 0 => simp; omega
        | 1 => simp; omega

/-- `evenOnesDFA` recognizes `evenOnesLang` identically. -/
theorem evenOnesDFA_lang : evenOnesDFA.lang = evenOnesLang := by
  funext w
  change ((evenOnesDFA.runFrom 0 w).val == 0) = ((w.count true) % 2 == 0)
  rw [evenOnesDFA_runFrom_val 0 w]
  simp

/-- `evenOnesLang` has exact Myhill–Nerode index `2`. -/
theorem evenOnes_nerodeIndex : nerodeIndex evenOnesLang = 2 := by
  have hle := (dfa_card_ge_nerodeIndex evenOnesDFA evenOnesDFA_lang).2.2
  rw [Fintype.card_fin] at hle
  have _hfin := (dfa_card_ge_nerodeIndex evenOnesDFA evenOnesDFA_lang).1
  let p : Fin 2 → List Bool := fun i => match i with | 0 => [] | 1 => [true]
  have h01 : evenOnesLang ([] ++ []) ≠ evenOnesLang ([true] ++ []) := by decide
  have hdist : PairwiseDistinguishable evenOnesLang p := by
    intro i j hij
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hij_val : i ≠ j := fun h => hij (Fin.ext h)
    match i, j with
    | 0, 0 => exact absurd rfl hij_val
    | 0, 1 => exact ⟨[], h01⟩
    | 1, 0 => exact ⟨[], h01.symm⟩
    | 1, 1 => exact absurd rfl hij_val
  have hge := pairwiseDistinguishable_le_nerodeIndex p hdist
  exact Nat.le_antisymm hle hge

/-- Auxiliary binary accumulator modulo `3` (MSB-first). -/
def div3Rem : Nat → List Bool → Nat
  | r, [] => r % 3
  | r, b :: bs => div3Rem ((2 * r + if b then 1 else 0) % 3) bs

/-- `DIV3_BINARY`: binary numbers (MSB-first, with `[]` representing `0`) divisible by `3`. -/
def div3BinaryLang (w : List Bool) : Bool :=
  div3Rem 0 w == 0

/-- Minimal `3`-state DFA recognizing `DIV3_BINARY`. -/
def div3BinaryDFA : AngDFA Bool (Fin 3) where
  start := 0
  step q a := ⟨(2 * q.val + if a then 1 else 0) % 3, Nat.mod_lt _ (by decide)⟩
  accept q := q.val == 0

private theorem div3BinaryDFA_runFrom_val (q : Fin 3) (w : List Bool) :
    (div3BinaryDFA.runFrom q w).val = div3Rem q.val w := by
  induction w generalizing q with
  | nil => simp [AngDFA.runFrom_nil, div3Rem]; omega
  | cons a w ih =>
      rw [AngDFA.runFrom_cons]
      have hstep : div3BinaryDFA.step q a =
          ⟨(2 * q.val + if a then 1 else 0) % 3, Nat.mod_lt _ (by decide)⟩ := rfl
      rw [hstep, ih]
      rfl

/-- `div3BinaryDFA` recognizes `div3BinaryLang` identically. -/
theorem div3BinaryDFA_lang : div3BinaryDFA.lang = div3BinaryLang := by
  funext w
  change ((div3BinaryDFA.runFrom 0 w).val == 0) = (div3Rem 0 w == 0)
  rw [div3BinaryDFA_runFrom_val 0 w]
  rfl

/-- `div3BinaryLang` has exact Myhill–Nerode index `3`. -/
theorem div3Binary_nerodeIndex : nerodeIndex div3BinaryLang = 3 := by
  have hle := (dfa_card_ge_nerodeIndex div3BinaryDFA div3BinaryDFA_lang).2.2
  rw [Fintype.card_fin] at hle
  have _hfin := (dfa_card_ge_nerodeIndex div3BinaryDFA div3BinaryDFA_lang).1
  let p : Fin 3 → List Bool := fun i => match i with | 0 => [] | 1 => [true] | 2 => [true, false]
  have h01 : div3BinaryLang ([] ++ []) ≠ div3BinaryLang ([true] ++ []) := by decide
  have h02 : div3BinaryLang ([] ++ []) ≠ div3BinaryLang ([true, false] ++ []) := by decide
  have h12 : div3BinaryLang ([true] ++ [true]) ≠ div3BinaryLang ([true, false] ++ [true]) := by
    decide
  have hdist : PairwiseDistinguishable div3BinaryLang p := by
    intro i j hij
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hij_val : i ≠ j := fun h => hij (Fin.ext h)
    match i, j with
    | 0, 0 => exact absurd rfl hij_val
    | 0, 1 => exact ⟨[], h01⟩
    | 0, 2 => exact ⟨[], h02⟩
    | 1, 0 => exact ⟨[], h01.symm⟩
    | 1, 1 => exact absurd rfl hij_val
    | 1, 2 => exact ⟨[true], h12⟩
    | 2, 0 => exact ⟨[], h02.symm⟩
    | 2, 1 => exact ⟨[true], h12.symm⟩
    | 2, 2 => exact absurd rfl hij_val
  have hge := pairwiseDistinguishable_le_nerodeIndex p hdist
  exact Nat.le_antisymm hle hge

/-- Auxiliary scanner tracking whether `[false, true]` (`"01"`) occurred, given whether the
previous bit was `false`. -/
def contains01From : Bool → List Bool → Bool
  | _, [] => false
  | prev0, b :: bs => if prev0 && b then true else contains01From (!b) bs

/-- `CONTAINS_01`: binary strings containing `"01"` (`[false, true]`) as a contiguous substring. -/
def contains01Lang (w : List Bool) : Bool :=
  contains01From false w

/-- Minimal `3`-state DFA recognizing `CONTAINS_01`. -/
def contains01DFA : AngDFA Bool (Fin 3) where
  start := 0
  step q a :=
    match q.val with
    | 0 => if a then 0 else 1
    | 1 => if a then 2 else 1
    | _ => 2
  accept q := q.val == 2

private theorem contains01DFA_runFrom_spec (q : Fin 3) (w : List Bool) :
    contains01DFA.accept (contains01DFA.runFrom q w) =
      match q.val with
      | 0 => contains01From false w
      | 1 => contains01From true w
      | _ => true := by
  induction w generalizing q with
  | nil =>
      rcases q with ⟨qv, hq⟩
      match qv with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
  | cons b w ih =>
      rw [AngDFA.runFrom_cons, ih]
      rcases q with ⟨qv, hq⟩
      match qv with
      | 0 => cases b <;> rfl
      | 1 => cases b <;> rfl
      | 2 => cases b <;> rfl

/-- `contains01DFA` recognizes `contains01Lang` identically. -/
theorem contains01DFA_lang : contains01DFA.lang = contains01Lang := by
  funext w
  exact contains01DFA_runFrom_spec 0 w

/-- `contains01Lang` has exact Myhill–Nerode index `3`. -/
theorem contains01_nerodeIndex : nerodeIndex contains01Lang = 3 := by
  have hle := (dfa_card_ge_nerodeIndex contains01DFA contains01DFA_lang).2.2
  rw [Fintype.card_fin] at hle
  have _hfin := (dfa_card_ge_nerodeIndex contains01DFA contains01DFA_lang).1
  let p : Fin 3 → List Bool := fun i => match i with | 0 => [] | 1 => [false] | 2 => [false, true]
  have h01 : contains01Lang ([] ++ [true]) ≠ contains01Lang ([false] ++ [true]) := by decide
  have h02 : contains01Lang ([] ++ []) ≠ contains01Lang ([false, true] ++ []) := by decide
  have h12 : contains01Lang ([false] ++ []) ≠ contains01Lang ([false, true] ++ []) := by decide
  have hdist : PairwiseDistinguishable contains01Lang p := by
    intro i j hij
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hij_val : i ≠ j := fun h => hij (Fin.ext h)
    match i, j with
    | 0, 0 => exact absurd rfl hij_val
    | 0, 1 => exact ⟨[true], h01⟩
    | 0, 2 => exact ⟨[], h02⟩
    | 1, 0 => exact ⟨[true], h01.symm⟩
    | 1, 1 => exact absurd rfl hij_val
    | 1, 2 => exact ⟨[], h12⟩
    | 2, 0 => exact ⟨[], h02.symm⟩
    | 2, 1 => exact ⟨[], h12.symm⟩
    | 2, 2 => exact absurd rfl hij_val
  have hge := pairwiseDistinguishable_le_nerodeIndex p hdist
  exact Nat.le_antisymm hle hge

/-- Enumerate all Boolean words of length at most `k` (shortest-first), used to short-circuit
equivalence queries before falling back to full product-automaton search. -/
def wordsUpToBool : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => wordsUpToBool k ++ wordsOfLenBool (k + 1)

/-- Computable `MAT` oracle backed by any concrete finite-state target DFA `M`: uses
`wordsUpToBool 3` as a fast short-circuit counterexample check before falling back to
`dfaEquivCheck`. -/
def matOfDFA {n : Nat} (M : AngDFA Bool (Fin n)) : MAT Bool where
  mq := M.eval
  eq H :=
    match (wordsUpToBool 3).find? (fun w => H.eval w != M.eval w) with
    | some γ => some γ
    | none => dfaEquivCheck [false, true] H M

/-- Whenever `matOfDFA M` returns `none`, `H` and `M` recognize the same language. -/
theorem matOfDFA_eq_none_iff {n : Nat} (M : AngDFA Bool (Fin n)) {k : Nat}
    (H : AngDFA Bool (Fin k)) :
    (matOfDFA M).eq H = none ↔ H.lang = M.lang := by
  dsimp only [matOfDFA]
  have halpha : ∀ a : Bool, a ∈ [false, true] := by intro a; cases a <;> decide
  cases hf : (wordsUpToBool 3).find? (fun w => H.eval w != M.eval w) with
  | none =>
      exact dfaEquivCheck_none_iff [false, true] halpha H M
  | some γ =>
      have hpred : (H.eval γ != M.eval γ) = true :=
        List.find?_some (p := fun w => H.eval w != M.eval w) hf
      have hne : H.eval γ ≠ M.eval γ := bne_iff_ne.mp hpred
      constructor
      · intro h0; cases h0
      · intro hlang; exact absurd (congrFun hlang γ) hne

/-- Kernel-verified `L*` execution on `EVEN_ONES`: terminates in `2` states (exact minimal
Myhill–Nerode index `2`) with `≤ 2` `EQ` calls recovering `evenOnesLang`. -/
theorem lstar_trace_evenOnes :
    ∃ res : LStarResult Bool,
      lstarLearn 2 [false, true] (matOfDFA evenOnesDFA) = some res ∧
      res.stateCount = 2 ∧
      res.stateCount = nerodeIndex evenOnesLang ∧
      res.hyp.lang = evenOnesLang ∧
      res.finalState.eqCount ≤ 2 := by
  have hres : (lstarLearn 2 [false, true] (matOfDFA evenOnesDFA)).isSome = true := rfl
  cases hl : lstarLearn 2 [false, true] (matOfDFA evenOnesDFA) with
  | none => rw [hl] at hres; cases hres
  | some res =>
      have hcnt : res.stateCount = 2 := by
        have h : (lstarLearn 2 [false, true] (matOfDFA evenOnesDFA)).map
            LStarResult.stateCount = some 2 := rfl
        rw [hl] at h
        exact Option.some.inj h
      have heq_cnt : res.finalState.eqCount ≤ 2 := by
        have h : (lstarLearn 2 [false, true] (matOfDFA evenOnesDFA)).any
            (fun r => r.finalState.eqCount ≤ 2) = true := rfl
        rw [hl] at h
        exact of_decide_eq_true h
      have hequiv : dfaEquivCheck [false, true] res.hyp evenOnesDFA = none := by
        have h : (lstarLearn 2 [false, true] (matOfDFA evenOnesDFA)).any
            (fun r => (dfaEquivCheck [false, true] r.hyp evenOnesDFA).isNone) = true := rfl
        rw [hl] at h
        simpa [Option.isNone_iff_eq_none] using h
      have halpha : ∀ a : Bool, a ∈ [false, true] := by intro a; cases a <;> decide
      have hlang := (dfaEquivCheck_none_iff [false, true] halpha res.hyp evenOnesDFA).mp hequiv
      exact ⟨res, rfl, hcnt, hcnt.trans evenOnes_nerodeIndex.symm,
        hlang.trans evenOnesDFA_lang, heq_cnt⟩

/-- Kernel-verified `L*` execution on `DIV3_BINARY`: terminates in `3` states (exact minimal
Myhill–Nerode index `3`) recovering `div3BinaryLang`. -/
theorem lstar_trace_div3Binary :
    ∃ res : LStarResult Bool,
      lstarLearn 3 [false, true] (matOfDFA div3BinaryDFA) = some res ∧
      res.stateCount = 3 ∧
      res.stateCount = nerodeIndex div3BinaryLang ∧
      res.hyp.lang = div3BinaryLang ∧
      res.finalState.eqCount ≤ 3 := by
  have hres : (lstarLearn 3 [false, true] (matOfDFA div3BinaryDFA)).isSome = true := rfl
  cases hl : lstarLearn 3 [false, true] (matOfDFA div3BinaryDFA) with
  | none => rw [hl] at hres; cases hres
  | some res =>
      have hcnt : res.stateCount = 3 := by
        have h : (lstarLearn 3 [false, true] (matOfDFA div3BinaryDFA)).map
            LStarResult.stateCount = some 3 := rfl
        rw [hl] at h
        exact Option.some.inj h
      have heq_cnt : res.finalState.eqCount ≤ 3 := by
        have h : (lstarLearn 3 [false, true] (matOfDFA div3BinaryDFA)).any
            (fun r => r.finalState.eqCount ≤ 3) = true := rfl
        rw [hl] at h
        exact of_decide_eq_true h
      have hequiv : dfaEquivCheck [false, true] res.hyp div3BinaryDFA = none := by
        have h : (lstarLearn 3 [false, true] (matOfDFA div3BinaryDFA)).any
            (fun r => (dfaEquivCheck [false, true] r.hyp div3BinaryDFA).isNone) = true := rfl
        rw [hl] at h
        simpa [Option.isNone_iff_eq_none] using h
      have halpha : ∀ a : Bool, a ∈ [false, true] := by intro a; cases a <;> decide
      have hlang := (dfaEquivCheck_none_iff [false, true] halpha res.hyp div3BinaryDFA).mp hequiv
      exact ⟨res, rfl, hcnt, hcnt.trans div3Binary_nerodeIndex.symm,
        hlang.trans div3BinaryDFA_lang, heq_cnt⟩

/-- Kernel-verified `L*` execution on `CONTAINS_01`: terminates in `3` states (exact minimal
Myhill–Nerode index `3`) recovering `contains01Lang`. -/
theorem lstar_trace_contains01 :
    ∃ res : LStarResult Bool,
      lstarLearn 3 [false, true] (matOfDFA contains01DFA) = some res ∧
      res.stateCount = 3 ∧
      res.stateCount = nerodeIndex contains01Lang ∧
      res.hyp.lang = contains01Lang ∧
      res.finalState.eqCount ≤ 3 := by
  have hres : (lstarLearn 3 [false, true] (matOfDFA contains01DFA)).isSome = true := rfl
  cases hl : lstarLearn 3 [false, true] (matOfDFA contains01DFA) with
  | none => rw [hl] at hres; cases hres
  | some res =>
      have hcnt : res.stateCount = 3 := by
        have h : (lstarLearn 3 [false, true] (matOfDFA contains01DFA)).map
            LStarResult.stateCount = some 3 := rfl
        rw [hl] at h
        exact Option.some.inj h
      have heq_cnt : res.finalState.eqCount ≤ 3 := by
        have h : (lstarLearn 3 [false, true] (matOfDFA contains01DFA)).any
            (fun r => r.finalState.eqCount ≤ 3) = true := rfl
        rw [hl] at h
        exact of_decide_eq_true h
      have hequiv : dfaEquivCheck [false, true] res.hyp contains01DFA = none := by
        have h : (lstarLearn 3 [false, true] (matOfDFA contains01DFA)).any
            (fun r => (dfaEquivCheck [false, true] r.hyp contains01DFA).isNone) = true := rfl
        rw [hl] at h
        simpa [Option.isNone_iff_eq_none] using h
      have halpha : ∀ a : Bool, a ∈ [false, true] := by intro a; cases a <;> decide
      have hlang := (dfaEquivCheck_none_iff [false, true] halpha res.hyp contains01DFA).mp hequiv
      exact ⟨res, rfl, hcnt, hcnt.trans contains01_nerodeIndex.symm,
        hlang.trans contains01DFA_lang, heq_cnt⟩

end PNP.Ang87LStarLearningTheorem



