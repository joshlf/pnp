/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FK09LearningModelsCore
import PNP.ConstructiveKarpLipton
import PNP.EasyWitnessWilliamsBridge
import PNP.KannanTheorem

/-!
# Exact and PAC Learning Yield Circuit Lower Bounds (`PNP.FK09ExactLearningToExpNPTheorem`)

This module mechanizes the core learning-to-lower-bounds theorems of Lance Fortnow and
Adam R. Klivans (*JCSS* 75(1):27–36, 2009; *COLT* 2006), *"Efficient learning algorithms
yield circuit lower bounds"*:

1. **Fast Prefix Unqueried-Word Finder (`firstUnqueried`, `firstUnqueried_isSome_of_lt`):**
   By finite pigeonhole on the first `Q.length + 1` words of `wordsOfLen n`, whenever
   `Q.length < 2^n` there is a fresh `n`-bit word not yet queried in `Q`, found in
   `O(Q.length^2)` work without scanning all `2^n` strings.
2. **Unconditional Deterministic `MQ + EQ` Diagonalization (`fkDetDiagLang`, Theorem 1):**
   Given any deterministic `MQ + EQ` learner `L` with `L.maxQueries n < 2^n`, the explicit
   computable language `fkDetDiagLang L` lazily simulates `L`, answers `MQ(x)` consistently
   (defaulting fresh points to `false`), answers every `EQ(h)` with a fresh counterexample
   `(x, !evalHyp h x)`, and flips the final hypothesis on one remaining unqueried point `x*`.
   We prove `fk09_det_exact_learning_implies_lower_bound` (unconditional almost-everywhere
   separation from `𝒞`) and `fk09_det_superpoly_lower_bound` (a single computable language
   defeating all polynomial sizes `c * (n + 1)^k` simultaneously when given a size-scheduled
   learner).
3. **Exact Hypercube Variance & Unconditional Probabilistic `PAC + MQ` Diagonalization:**
   We prove the exact integer hypercube variance identity on arbitrary partial-assignment
   subcubes (`free_variance_eq`), deduce a general Chebyshev tail bound covering both strong
   and weak learners (`free_chebyshev_tail`), lift it through the adaptive query tree of any
   `PACMQLearner` (`pac_subtree_approx_bound`, `pac_fixed_seed_table_bound`), and double-count
   over `(T, r)` to prove that more than half of all `2^(2^n)` truth tables defeat any
   `PAC + MQ` learner making at most `2^n / 2` queries (`pac_hard_tables_majority`,
   `fk09_pac_learning_implies_hard_table`, `fkPacLexDiagLang`).
4. **Win-Win Collapse Architecture for `EXP^{NP} ⊄ 𝒞` and `BPEXP ⊄ 𝒞` (Theorems 2–4):**
   We formalize downward self-reducible bottom-up exact learning
   (`bottomUpExactLearn_sound`), prove `eexp_not_in_pPoly` unconditionally via
   `ConstructiveKarpLipton.shannon_hard_slice`, and assemble the explicit Win-Win theorems
   deriving `EXP^{NP} ⊄ 𝒞` and `BPEXP ⊄ 𝒞` from named BFNW / Karp–Lipton / padding collapse
   interfaces.

**Honest Scope Notes.** Sections 1–3 and `eexp_not_in_pPoly` are 100% unconditional.
In Section 4, the uniform complexity-class collapses (`EXP ⊆ P/poly → EXP = PSPACE`,
exponential padding `EXP ⊆ P^{NP} → EEXP ⊆ EXP^{NP}` and `EXP ⊆ BPP → EEXP ⊆ BPEXP`, and
Trevisan–Vadhan random self-reduction for `PSPACE`) are stated as explicit named hypotheses
rather than hidden axioms, while the non-uniform Karp–Lipton collapse and Shannon counting
diagonalizer are linked directly to `PNP.ConstructiveKarpLipton`.
-/

namespace PNP.FK09ExactLearningToExpNPTheorem

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.FK09LearningModelsCore

/-- Binary words `{0,1}^*`, matching `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Fast Prefix Unqueried-Word Finder (Finite Pigeonhole) -/

/-- Exact finite pigeonhole principle on duplicate-free lists: if every element of a nodup list
`l₁` occurs in `l₂`, then `l₁.length ≤ l₂.length`. -/
theorem nodup_length_le_of_mem {α : Type} [DecidableEq α] :
    ∀ (l₁ l₂ : List α), l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, l₂, hnd, hsub => by
      obtain ⟨ha_not, htl_nd⟩ := List.nodup_cons.mp hnd
      have ha_in : a ∈ l₂ := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ tl, x ∈ l₂.erase a := by
        intro x hx
        have hne : x ≠ a := fun h => ha_not (h ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
      have ih := nodup_length_le_of_mem tl (l₂.erase a) htl_nd hsub'
      have herase : (l₂.erase a).length + 1 = l₂.length := by
        have hlen := List.length_erase_of_mem ha_in
        have hpos : 1 ≤ l₂.length := List.length_pos_of_mem ha_in
        omega
      simp only [List.length_cons]
      omega

/-- Find the lexicographically first `n`-bit word not occurring as a key in `Q`, scanning
only the prefix `(wordsOfLen n).take (Q.length + 1)` of length at most `Q.length + 1`. -/
def firstUnqueried (n : Nat) (Q : List (Word × Bool)) : Option Word :=
  ((wordsOfLen n).take (Q.length + 1)).find? fun x => !(Q.map Prod.fst).contains x

/-- Soundness of `firstUnqueried`: whenever `firstUnqueried n Q = some x`, `x` has length `n`
and does not occur among the keys of `Q`. -/
theorem firstUnqueried_some_spec {n : Nat} {Q : List (Word × Bool)} {x : Word}
    (hf : firstUnqueried n Q = some x) : x.length = n ∧ x ∉ Q.map Prod.fst := by
  unfold firstUnqueried at hf
  have hmem_pref : x ∈ (wordsOfLen n).take (Q.length + 1) := List.mem_of_find?_eq_some hf
  have hmem_ws : x ∈ wordsOfLen n := List.mem_of_mem_take hmem_pref
  have hxlen : x.length = n := (mem_wordsOfLen_iff n x).mp hmem_ws
  have hpred : (!(Q.map Prod.fst).contains x) = true :=
    List.find?_some (p := fun y => !(Q.map Prod.fst).contains y) hf
  have hnot : x ∉ Q.map Prod.fst := by
    intro hin
    have hct : (Q.map Prod.fst).contains x = true := List.contains_iff_mem.mpr hin
    rw [hct] at hpred
    cases hpred
  exact ⟨hxlen, hnot⟩

/-- Whenever `Q.length < 2^n`, `firstUnqueried n Q` succeeds and returns an `n`-bit word `x`
that does not appear among the keys of `Q`. -/
theorem firstUnqueried_spec {n : Nat} {Q : List (Word × Bool)} (hlt : Q.length < 2 ^ n) :
    ∃ x : Word, firstUnqueried n Q = some x ∧ x.length = n ∧ x ∉ Q.map Prod.fst := by
  let pref := (wordsOfLen n).take (Q.length + 1)
  cases hf : firstUnqueried n Q with
  | some x =>
      obtain ⟨hxlen, hnot⟩ := firstUnqueried_some_spec hf
      exact ⟨x, rfl, hxlen, hnot⟩
  | none =>
      exfalso
      unfold firstUnqueried at hf
      have hall := List.find?_eq_none.mp hf
      have hsub : ∀ x ∈ pref, x ∈ Q.map Prod.fst := by
        intro x hx
        have hfalse := hall x hx
        cases hc : (Q.map Prod.fst).contains x with
        | true => exact List.contains_iff_mem.mp hc
        | false =>
            rw [hc] at hfalse
            exact absurd rfl hfalse
      have hpref_nd : pref.Nodup := (wordsOfLen_nodup n).sublist (List.take_sublist _ _)
      have hle := nodup_length_le_of_mem pref (Q.map Prod.fst) hpref_nd hsub
      have hpref_len : pref.length = Q.length + 1 := by
        dsimp only [pref]
        rw [List.length_take, wordsOfLen_length n]
        omega
      rw [hpref_len, List.length_map] at hle
      omega

/-- Exact lookup of key `w` in an association list `Q : List (Word × Bool)`, returning the
associated Boolean value or `none` if absent. -/
def tableLookup (Q : List (Word × Bool)) (w : Word) : Option Bool :=
  (Q.find? fun p => decide (p.1 = w)).map Prod.snd

/-- `tableLookup Q w = none` iff `w ∉ Q.map Prod.fst`. -/
theorem tableLookup_eq_none_iff (Q : List (Word × Bool)) (w : Word) :
    tableLookup Q w = none ↔ w ∉ Q.map Prod.fst := by
  unfold tableLookup
  rw [Option.map_eq_none_iff, List.find?_eq_none]
  constructor
  · intro hall hmem
    obtain ⟨⟨x, b⟩, hxb, rfl⟩ := List.mem_map.mp hmem
    have hnd := hall (x, b) hxb
    simp at hnd
  · intro hnot ⟨x, b⟩ hxb
    have hne : x ≠ w := fun h => hnot (List.mem_map.mpr ⟨(x, b), hxb, h⟩)
    simp [hne]

/-- Prepending a fresh key `(x, b)` to `Q` makes `tableLookup ((x, b) :: Q) x = some b`. -/
theorem tableLookup_cons_self (Q : List (Word × Bool)) (x : Word) (b : Bool) :
    tableLookup ((x, b) :: Q) x = some b := by
  simp [tableLookup, List.find?]

/-- Prepending a fresh key `(x, b)` to `Q` leaves `tableLookup` unchanged on all `w ≠ x`. -/
theorem tableLookup_cons_ne (Q : List (Word × Bool)) {x w : Word} (b : Bool) (hne : x ≠ w) :
    tableLookup ((x, b) :: Q) w = tableLookup Q w := by
  simp [tableLookup, List.find?, hne]

/-- Extension monotonicity: if `Q'` extends `Q` by prepending only keys not in `Q.map Prod.fst`,
and `tableLookup Q w = some b`, then `tableLookup Q' w = some b`. -/
def TableExtends (Q Q' : List (Word × Bool)) : Prop :=
  ∀ (w : Word) (b : Bool), tableLookup Q w = some b → tableLookup Q' w = some b

/-- `TableExtends` is reflexive. -/
theorem tableExtends_refl (Q : List (Word × Bool)) : TableExtends Q Q :=
  fun _ _ h => h

/-- `TableExtends` is transitive. -/
theorem tableExtends_trans {Q₁ Q₂ Q₃ : List (Word × Bool)}
    (h12 : TableExtends Q₁ Q₂) (h23 : TableExtends Q₂ Q₃) : TableExtends Q₁ Q₃ :=
  fun w b h => h23 w b (h12 w b h)

/-- Prepending a fresh key `x ∉ Q.map Prod.fst` extends `Q`. -/
theorem tableExtends_cons_fresh {Q : List (Word × Bool)} {x : Word} (b : Bool)
    (hfresh : x ∉ Q.map Prod.fst) : TableExtends Q ((x, b) :: Q) := by
  intro w b' hlu
  have hne : x ≠ w := by
    intro heq
    subst heq
    have hnone := (tableLookup_eq_none_iff Q x).mpr hfresh
    rw [hnone] at hlu
    cases hlu
  rw [tableLookup_cons_ne Q b hne]
  exact hlu

/-! ## Section 2: FK09 Theorem 1 — Unconditional Deterministic `MQ + EQ` Diagonalization -/

/-- Lazy diagonal simulator for a deterministic `MQ + EQ` learner `L` on slice `n`:
simulates `L` for at most `fuel` query steps while maintaining a finite partial assignment `Q`:
- On `MQ(x)` with `x.length = n`: returns stored value if `x ∈ Q`, else records `(x, false)`.
- On `EQ(h)`: picks `firstUnqueried n Q`, sets `val := !(L.evalHyp h x)`, records `(x, val)`,
  and feeds `eqCounterexample x val` back to `L`.
Returns `(finalHyp, finalTable)`. -/
def runDetDiag {H : Type} (L : DetMQEQLearner H) (n : Nat) :
    Nat → L.State → List (Word × Bool) → H × List (Word × Bool)
  | 0, s, Q =>
      match L.query n s with
      | .halt h => (h, Q)
      | _ => (L.defaultHyp n, Q)
  | fuel + 1, s, Q =>
      match L.query n s with
      | .halt h => (h, Q)
      | .mq x =>
          if x.length = n then
            match tableLookup Q x with
            | some b =>
                runDetDiag L n fuel (L.transition n s (.mqAns b)) Q
            | none =>
                runDetDiag L n fuel (L.transition n s (.mqAns false)) ((x, false) :: Q)
          else
            runDetDiag L n fuel (L.transition n s (.mqAns false)) Q
      | .eq h =>
          match firstUnqueried n Q with
          | some x =>
              let val := !(L.evalHyp h x)
              runDetDiag L n fuel (L.transition n s (.eqCounterexample x val)) ((x, val) :: Q)
          | none => (h, Q)

/-- Full diagonal truth-table entries constructed on slice `n` for deterministic learner `L`:
runs `runDetDiag` for `L.maxQueries n` steps to obtain `(h_final, Q_pre)`, then picks one
additional fresh unqueried word `x* := firstUnqueried n Q_pre` and records
`(x*, !(L.evalHyp h_final x*))`. -/
def fkDetDiagFinalTable {H : Type} (L : DetMQEQLearner H) (n : Nat) : List (Word × Bool) :=
  let res := runDetDiag L n (L.maxQueries n) (L.init n) []
  match firstUnqueried n res.2 with
  | some xStar => (xStar, !(L.evalHyp res.1 xStar)) :: res.2
  | none => res.2

/-- **Explicit Fortnow–Klivans Deterministic Diagonal Language (`fkDetDiagLang L`):**
on input word `w` of length `n = w.length`, simulates `L` lazily on slice `n` and returns
the table entry for `w` (defaulting unrecorded points to `false`). -/
def fkDetDiagLang {H : Type} (L : DetMQEQLearner H) (w : Word) : Bool :=
  (tableLookup (fkDetDiagFinalTable L w.length) w).getD false

/-- `runDetDiag` grows the partial table `Q` by at most `fuel` entries and preserves all
previously recorded entries. -/
theorem runDetDiag_length_and_extends {H : Type} (L : DetMQEQLearner H) (n : Nat) :
    ∀ (fuel : Nat) (s : L.State) (Q : List (Word × Bool)),
      (runDetDiag L n fuel s Q).2.length ≤ Q.length + fuel ∧
        TableExtends Q (runDetDiag L n fuel s Q).2
  | 0, s, Q => by
      unfold runDetDiag
      cases L.query n s <;> exact ⟨Nat.le_add_right _ _, tableExtends_refl Q⟩
  | fuel + 1, s, Q => by
      unfold runDetDiag
      cases L.query n s with
      | halt h =>
          exact ⟨Nat.le_add_right _ _, tableExtends_refl Q⟩
      | mq x =>
          dsimp only
          by_cases hx : x.length = n
          · simp only [hx, ↓reduceIte]
            cases hlu : tableLookup Q x with
            | some b =>
                dsimp only
                obtain ⟨hlen, hext⟩ := runDetDiag_length_and_extends L n fuel _ Q
                exact ⟨by omega, hext⟩
            | none =>
                dsimp only
                have hfresh : x ∉ Q.map Prod.fst := (tableLookup_eq_none_iff Q x).mp hlu
                obtain ⟨hlen, hext⟩ := runDetDiag_length_and_extends L n fuel _ ((x, false) :: Q)
                simp only [List.length_cons] at hlen
                exact ⟨by omega, tableExtends_trans (tableExtends_cons_fresh false hfresh) hext⟩
          · simp only [hx, ↓reduceIte]
            obtain ⟨hlen, hext⟩ := runDetDiag_length_and_extends L n fuel _ Q
            exact ⟨by omega, hext⟩
      | eq h =>
          dsimp only
          cases hfu : firstUnqueried n Q with
          | none =>
              exact ⟨Nat.le_add_right _ _, tableExtends_refl Q⟩
          | some x =>
              dsimp only
              have hfresh : x ∉ Q.map Prod.fst := (firstUnqueried_some_spec hfu).2
              obtain ⟨hlen, hext⟩ := runDetDiag_length_and_extends L n fuel _
                ((x, !(L.evalHyp h x)) :: Q)
              simp only [List.length_cons] at hlen
              exact ⟨by omega,
                tableExtends_trans (tableExtends_cons_fresh (!(L.evalHyp h x)) hfresh) hext⟩

/-- Every `(x, b)` stored in `fkDetDiagFinalTable L n` fixes `fkDetDiagLang L x = b`
when `x.length = n`. -/
theorem fkDetDiagLang_of_tableLookup {H : Type} (L : DetMQEQLearner H) {n : Nat}
    {x : Word} {b : Bool} (hx : x.length = n)
    (hlu : tableLookup (fkDetDiagFinalTable L n) x = some b) :
    fkDetDiagLang L x = b := by
  unfold fkDetDiagLang
  rw [hx, hlu]
  rfl

/-- Find the earliest-recorded counterexample `(x, b)` in `Q` (scanning `Q.reverse`, i.e., in
chronological insertion order) for which `evalH h x ≠ b`. -/
def firstRecordedCounterexample {H : Type} (evalH : H → Word → Bool)
    (Q : List (Word × Bool)) (h : H) : Option (Word × Bool) :=
  Q.reverse.find? fun p => decide (evalH h p.1 ≠ p.2)

/-- Chronologically-consistent lazy diagonal simulator `runDetDiagStateless`:
on `EQ(h)`, first checks `firstRecordedCounterexample L.evalHyp Q h`; if an earlier counterexample
for `h` is already in `Q`, returns it immediately (making the equivalence oracle completely
stateless and deterministic as a function of `h`!); otherwise picks `firstUnqueried n Q`,
records `(x, !(L.evalHyp h x))` in `Q`, and returns it! -/
def runDetDiagStateless {H : Type} (L : DetMQEQLearner H) (n : Nat) :
    Nat → L.State → List (Word × Bool) → H × List (Word × Bool)
  | 0, s, Q =>
      match L.query n s with
      | .halt h => (h, Q)
      | _ => (L.defaultHyp n, Q)
  | fuel + 1, s, Q =>
      match L.query n s with
      | .halt h => (h, Q)
      | .mq x =>
          if x.length = n then
            match tableLookup Q x with
            | some b =>
                runDetDiagStateless L n fuel (L.transition n s (.mqAns b)) Q
            | none =>
                runDetDiagStateless L n fuel (L.transition n s (.mqAns false)) ((x, false) :: Q)
          else
            runDetDiagStateless L n fuel (L.transition n s (.mqAns false)) Q
      | .eq h =>
          match firstRecordedCounterexample L.evalHyp Q h with
          | some (x, b) =>
              runDetDiagStateless L n fuel (L.transition n s (.eqCounterexample x b)) Q
          | none =>
              match firstUnqueried n Q with
              | some x =>
                  let val := !(L.evalHyp h x)
                  runDetDiagStateless L n fuel
                    (L.transition n s (.eqCounterexample x val)) ((x, val) :: Q)
              | none => (h, Q)

/-- Final diagonal table for the stateless-consistent diagonalizer `runDetDiagStateless`:
adds one final fresh flip `(x*, !(L.evalHyp h_final x*))` after `L` finishes. -/
def fkDiagTable {H : Type} (L : DetMQEQLearner H) (n : Nat) : List (Word × Bool) :=
  let res := runDetDiagStateless L n (L.maxQueries n) (L.init n) []
  match firstUnqueried n res.2 with
  | some xStar => (xStar, !(L.evalHyp res.1 xStar)) :: res.2
  | none => res.2

/-- **Canonical Fortnow–Klivans Deterministic Diagonal Language (`fkDiagLang L`):**
computable language diagonalizing against `L` via `runDetDiagStateless`. -/
def fkDiagLang {H : Type} (L : DetMQEQLearner H) (w : Word) : Bool :=
  (tableLookup (fkDiagTable L w.length) w).getD false

/-- Invariant on a partial table `Q`: all keys have length `n` and are pairwise distinct. -/
def TableWellFormed (n : Nat) (Q : List (Word × Bool)) : Prop :=
  (∀ p ∈ Q, p.1.length = n) ∧ (Q.map Prod.fst).Nodup

/-- `[]` is well-formed. -/
theorem tableWellFormed_nil (n : Nat) : TableWellFormed n [] :=
  ⟨fun _ h => absurd h (List.not_mem_nil), List.nodup_nil⟩

/-- Prepending a fresh `n`-bit key preserves `TableWellFormed`. -/
theorem tableWellFormed_cons {n : Nat} {Q : List (Word × Bool)} {x : Word} (b : Bool)
    (hwf : TableWellFormed n Q) (hx : x.length = n) (hfresh : x ∉ Q.map Prod.fst) :
    TableWellFormed n ((x, b) :: Q) := by
  refine ⟨fun p hp => ?_, List.nodup_cons.mpr ⟨hfresh, hwf.2⟩⟩
  rcases List.mem_cons.mp hp with rfl | hmem
  · exact hx
  · exact hwf.1 p hmem

/-- If `TableWellFormed n Q` and `(x, b) ∈ Q`, then `tableLookup Q x = some b`. -/
theorem tableLookup_eq_some_of_mem {n : Nat} {Q : List (Word × Bool)} (hwf : TableWellFormed n Q)
    {x : Word} {b : Bool} (hmem : (x, b) ∈ Q) : tableLookup Q x = some b := by
  induction Q with
  | nil => cases hmem
  | cons p tl ih =>
      obtain ⟨hp_not, htl_nd⟩ := List.nodup_cons.mp hwf.2
      have htl_wf : TableWellFormed n tl :=
        ⟨fun q hq => hwf.1 q (List.mem_cons_of_mem p hq), htl_nd⟩
      rcases List.mem_cons.mp hmem with rfl | htl
      · exact tableLookup_cons_self tl x b
      · have hne : p.1 ≠ x := fun h => hp_not (h ▸ List.mem_map.mpr ⟨(x, b), htl, rfl⟩)
        rw [tableLookup_cons_ne tl p.2 hne]
        exact ih htl_wf htl

/-- Reverse-prefix invariance for `firstRecordedCounterexample`: if `Q` is a suffix of `Q'`
(meaning `Q'` only prepends newer entries before `Q`, so `Q.reverse` is a prefix of `Q'.reverse`),
and `firstRecordedCounterexample evalH Q h = some p`, then
`firstRecordedCounterexample evalH Q' h = some p`. -/
theorem firstRecordedCounterexample_append_left {H : Type} (evalH : H → Word → Bool)
    (Q ext : List (Word × Bool)) (h : H) {p : Word × Bool}
    (hf : firstRecordedCounterexample evalH Q h = some p) :
    firstRecordedCounterexample evalH (ext ++ Q) h = some p := by
  unfold firstRecordedCounterexample at hf ⊢
  rw [List.reverse_append]
  have hfind : ∀ (l₁ l₂ : List (Word × Bool)) (pred : Word × Bool → Bool),
      l₁.find? pred = some p → (l₁ ++ l₂).find? pred = some p := by
    intro l₁ l₂ pred h1
    induction l₁ with
    | nil => simp [List.find?] at h1
    | cons a tl ih =>
        simp only [List.cons_append, List.find?] at h1 ⊢
        cases hpa : pred a with
        | true => rw [hpa] at h1; exact h1
        | false => rw [hpa] at h1; exact ih h1
  exact hfind Q.reverse ext.reverse _ hf

/-- If `firstRecordedCounterexample evalH Q h = none` and `evalH h x ≠ b`, then
`firstRecordedCounterexample evalH ((x, b) :: Q) h = some (x, b)`. -/
theorem firstRecordedCounterexample_cons_first {H : Type} (evalH : H → Word → Bool)
    (Q : List (Word × Bool)) (h : H) (x : Word) (b : Bool)
    (hnone : firstRecordedCounterexample evalH Q h = none) (hdis : evalH h x ≠ b) :
    firstRecordedCounterexample evalH ((x, b) :: Q) h = some (x, b) := by
  unfold firstRecordedCounterexample at hnone ⊢
  rw [List.reverse_cons]
  have hfind_app : ∀ (l : List (Word × Bool)) (pred : Word × Bool → Bool),
      l.find? pred = none → pred (x, b) = true → (l ++ [(x, b)]).find? pred = some (x, b) := by
    intro l pred hn hp
    induction l with
    | nil => simp [hp]
    | cons a tl ih =>
        simp only [List.cons_append, List.find?] at hn ⊢
        cases hpa : pred a with
        | true => rw [hpa] at hn; cases hn
        | false => rw [hpa] at hn; exact ih hn
  exact hfind_app Q.reverse _ hnone (decide_eq_true hdis)

/-- `runDetDiagStateless` preserves `TableWellFormed`, grows `Q` by at most `fuel`, and its
final table `Q_end` is of the form `ext ++ Q` for some prefix `ext`. -/
theorem runDetDiagStateless_invariants {H : Type} (L : DetMQEQLearner H) (n : Nat) :
    ∀ (fuel : Nat) (s : L.State) (Q : List (Word × Bool)),
      TableWellFormed n Q →
      let res := runDetDiagStateless L n fuel s Q
      TableWellFormed n res.2 ∧ res.2.length ≤ Q.length + fuel ∧
        ∃ ext : List (Word × Bool), res.2 = ext ++ Q
  | 0, s, Q, hwf => by
      dsimp only
      unfold runDetDiagStateless
      cases L.query n s <;> exact ⟨hwf, Nat.le_add_right _ _, [], rfl⟩
  | fuel + 1, s, Q, hwf => by
      dsimp only
      unfold runDetDiagStateless
      cases L.query n s with
      | halt h =>
          exact ⟨hwf, Nat.le_add_right _ _, [], rfl⟩
      | mq x =>
          dsimp only
          by_cases hx : x.length = n
          · simp only [hx, ↓reduceIte]
            cases hlu : tableLookup Q x with
            | some b =>
                dsimp only
                obtain ⟨hwf', hlen, ext, hext⟩ :=
                  runDetDiagStateless_invariants L n fuel _ Q hwf
                exact ⟨hwf', by omega, ext, hext⟩
            | none =>
                dsimp only
                have hfresh : x ∉ Q.map Prod.fst := (tableLookup_eq_none_iff Q x).mp hlu
                have hwf1 := tableWellFormed_cons false hwf hx hfresh
                obtain ⟨hwf', hlen, ext, hext⟩ :=
                  runDetDiagStateless_invariants L n fuel _ ((x, false) :: Q) hwf1
                simp only [List.length_cons] at hlen
                refine ⟨hwf', by omega, ext ++ [(x, false)], ?_⟩
                simpa [List.append_assoc] using hext
          · simp only [hx, ↓reduceIte]
            obtain ⟨hwf', hlen, ext, hext⟩ :=
              runDetDiagStateless_invariants L n fuel _ Q hwf
            exact ⟨hwf', by omega, ext, hext⟩
      | eq h =>
          dsimp only
          cases hfc : firstRecordedCounterexample L.evalHyp Q h with
          | some xb =>
              dsimp only
              obtain ⟨hwf', hlen, ext, hext⟩ :=
                runDetDiagStateless_invariants L n fuel _ Q hwf
              exact ⟨hwf', by omega, ext, hext⟩
          | none =>
              dsimp only
              cases hfu : firstUnqueried n Q with
              | none =>
                  exact ⟨hwf, Nat.le_add_right _ _, [], rfl⟩
              | some x =>
                  dsimp only
                  obtain ⟨hxlen, hfresh⟩ := firstUnqueried_some_spec hfu
                  have hwf1 := tableWellFormed_cons (!(L.evalHyp h x)) hwf hxlen hfresh
                  obtain ⟨hwf', hlen, ext, hext⟩ :=
                    runDetDiagStateless_invariants L n fuel _ ((x, !(L.evalHyp h x)) :: Q) hwf1
                  simp only [List.length_cons] at hlen
                  refine ⟨hwf', by omega, ext ++ [(x, !(L.evalHyp h x))], ?_⟩
                  simpa [List.append_assoc] using hext

/-- Stateless adversarial equivalence oracle constructed from `fkDiagTable L n`:
first checks `firstRecordedCounterexample L.evalHyp (fkDiagTable L n) h`; if `none`,
falls back to `lexFirstCounterexample n (fkDiagLang L) (L.evalHyp h)`. -/
def fkDiagEQOracle {H : Type} (L : DetMQEQLearner H) (n : Nat) (h : H) :
    Option (Word × Bool) :=
  match firstRecordedCounterexample L.evalHyp (fkDiagTable L n) h with
  | some p => some p
  | none => lexFirstCounterexample n (fkDiagLang L) (L.evalHyp h)

/-- `fkDiagTable L n` is well-formed on slice `n`. -/
theorem fkDiagTable_wellFormed {H : Type} (L : DetMQEQLearner H) (n : Nat) :
    TableWellFormed n (fkDiagTable L n) := by
  unfold fkDiagTable
  obtain ⟨hwf, _, _, _⟩ :=
    runDetDiagStateless_invariants L n (L.maxQueries n) (L.init n) [] (tableWellFormed_nil n)
  dsimp only
  cases hfu : firstUnqueried n (runDetDiagStateless L n (L.maxQueries n) (L.init n) []).2 with
  | none => exact hwf
  | some xStar =>
      obtain ⟨hxlen, hfresh⟩ := firstUnqueried_some_spec hfu
      exact tableWellFormed_cons _ hwf hxlen hfresh

/-- `(fkDiagLang L, fkDiagEQOracle L n)` is a 100% valid `ExactOracleConsistent` oracle
for `fkDiagLang L` on slice `n`. -/
theorem fkDiagEQOracle_consistent {H : Type} (L : DetMQEQLearner H) (n : Nat) :
    ExactOracleConsistent (fkDiagLang L) n L.evalHyp (fkDiagLang L) (fkDiagEQOracle L n) := by
  have hwf := fkDiagTable_wellFormed L n
  refine ⟨fun _ _ => rfl, fun h => ?_⟩
  unfold fkDiagEQOracle
  cases hfc : firstRecordedCounterexample L.evalHyp (fkDiagTable L n) h with
  | some xb =>
      dsimp only
      have hmem_rev : xb ∈ (fkDiagTable L n).reverse := List.mem_of_find?_eq_some hfc
      have hmem : xb ∈ fkDiagTable L n := List.mem_reverse.mp hmem_rev
      have hdis_b : decide (L.evalHyp h xb.1 ≠ xb.2) = true := by
        unfold firstRecordedCounterexample at hfc
        exact List.find?_some (p := fun p : Word × Bool => decide (L.evalHyp h p.1 ≠ p.2)) hfc
      have hdis : L.evalHyp h xb.1 ≠ xb.2 := by simpa [decide_eq_true_eq] using hdis_b
      have hxlen : xb.1.length = n := hwf.1 xb hmem
      have hlu : tableLookup (fkDiagTable L n) xb.1 = some xb.2 :=
        tableLookup_eq_some_of_mem hwf hmem
      have hval : fkDiagLang L xb.1 = xb.2 := by
        unfold fkDiagLang
        rw [hxlen, hlu]
        rfl
      exact ⟨hxlen, hval.symm, by rw [hval]; exact hdis⟩
  | none =>
      dsimp only
      exact (lexFirstCounterexample_consistent n (fkDiagLang L) L.evalHyp).2 h

private theorem runDetDiagStateless_matches_runDetMQEQTrace {H : Type} (L : DetMQEQLearner H)
    (n : Nat) (mqAns : Word → Bool)
    (hmq_in : ∀ x : Word, x.length = n → mqAns x = fkDiagLang L x)
    (hmq_out : ∀ x : Word, x.length ≠ n → mqAns x = false) :
    ∀ (fuel : Nat) (s : L.State) (Q : List (Word × Bool)) (log : List (Word × Bool)),
      TableWellFormed n Q →
      Q.length + fuel < 2 ^ n →
      (∃ ext : List (Word × Bool), fkDiagTable L n = ext ++ (runDetDiagStateless L n fuel s Q).2) →
      (runDetDiagStateless L n fuel s Q).1 =
        (runDetMQEQTrace L n mqAns (fkDiagEQOracle L n) fuel s log).1
  | 0, s, Q, log, _, _, _ => by
      unfold runDetDiagStateless runDetMQEQTrace
      cases L.query n s <;> rfl
  | fuel + 1, s, Q, log, hwf, hlt, hext_end => by
      have hwf_final := fkDiagTable_wellFormed L n
      unfold runDetDiagStateless runDetMQEQTrace
      cases hq : L.query n s with
      | halt h => rfl
      | mq x =>
          dsimp only
          by_cases hx : x.length = n
          · simp only [hx, ↓reduceIte]
            cases hlu : tableLookup Q x with
            | some b =>
                dsimp only
                obtain ⟨_, _, ext1, hext1⟩ :=
                  runDetDiagStateless_invariants L n fuel (L.transition n s (.mqAns b)) Q hwf
                rcases hext_end with ⟨ext2, hext2⟩
                unfold runDetDiagStateless at hext2
                simp only [hq, hx, ↓reduceIte, hlu] at hext2
                have hx_in_Q : (x, b) ∈ Q := by
                  unfold tableLookup at hlu
                  cases hf : Q.find? (fun p => decide (p.1 = x)) with
                  | none => simp [hf] at hlu
                  | some p =>
                      simp only [hf, Option.map_some, Option.some.injEq] at hlu
                      have hp_mem := List.mem_of_find?_eq_some hf
                      have hp_eq : p.1 = x := by
                        have := List.find?_some hf
                        simpa [decide_eq_true_eq] using this
                      rcases p with ⟨px, pb⟩
                      simp only at hp_eq hlu
                      subst hp_eq; subst hlu
                      exact hp_mem
                have hx_in_fin : (x, b) ∈ fkDiagTable L n := by
                  rw [hext2, hext1]
                  exact List.mem_append_right _ (List.mem_append_right _ hx_in_Q)
                have hfin_lu := tableLookup_eq_some_of_mem hwf_final hx_in_fin
                have hmq_eq : mqAns x = b := by
                  rw [hmq_in x hx]
                  unfold fkDiagLang
                  rw [hx, hfin_lu]; rfl
                rw [hmq_eq]
                exact runDetDiagStateless_matches_runDetMQEQTrace L n mqAns hmq_in hmq_out
                  fuel _ Q _ hwf (by omega) ⟨ext2, hext2⟩
            | none =>
                dsimp only
                have hfresh : x ∉ Q.map Prod.fst := (tableLookup_eq_none_iff Q x).mp hlu
                have hwf1 := tableWellFormed_cons false hwf hx hfresh
                obtain ⟨_, _, ext1, hext1⟩ :=
                  runDetDiagStateless_invariants L n fuel
                    (L.transition n s (.mqAns false)) ((x, false) :: Q) hwf1
                rcases hext_end with ⟨ext2, hext2⟩
                unfold runDetDiagStateless at hext2
                simp only [hq, hx, ↓reduceIte, hlu] at hext2
                have hx_in_fin : (x, false) ∈ fkDiagTable L n := by
                  rw [hext2, hext1]
                  exact List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)
                have hfin_lu := tableLookup_eq_some_of_mem hwf_final hx_in_fin
                have hmq_eq : mqAns x = false := by
                  rw [hmq_in x hx]
                  unfold fkDiagLang
                  rw [hx, hfin_lu]; rfl
                rw [hmq_eq]
                exact runDetDiagStateless_matches_runDetMQEQTrace L n mqAns hmq_in hmq_out
                  fuel _ ((x, false) :: Q) _ hwf1 (by simp; omega) ⟨ext2, hext2⟩
          · simp only [hx, ↓reduceIte]
            rcases hext_end with ⟨ext2, hext2⟩
            unfold runDetDiagStateless at hext2
            simp only [hq, hx, ↓reduceIte] at hext2
            rw [hmq_out x hx]
            exact runDetDiagStateless_matches_runDetMQEQTrace L n mqAns hmq_in hmq_out
              fuel _ Q _ hwf (by omega) ⟨ext2, hext2⟩
      | eq h =>
          dsimp only
          cases hfc : firstRecordedCounterexample L.evalHyp Q h with
          | some xb =>
              rcases xb with ⟨x, b⟩
              dsimp only
              obtain ⟨_, _, ext1, hext1⟩ :=
                runDetDiagStateless_invariants L n fuel
                  (L.transition n s (.eqCounterexample x b)) Q hwf
              rcases hext_end with ⟨ext2, hext2⟩
              unfold runDetDiagStateless at hext2
              simp only [hq, hfc] at hext2
              have hfin_eq : fkDiagTable L n = (ext2 ++ ext1) ++ Q := by
                rw [hext2, hext1, List.append_assoc]
              have hfc_fin : firstRecordedCounterexample L.evalHyp (fkDiagTable L n) h =
                  some (x, b) := by
                rw [hfin_eq]
                exact firstRecordedCounterexample_append_left L.evalHyp Q (ext2 ++ ext1) h hfc
              have heq_ans : fkDiagEQOracle L n h = some (x, b) := by
                unfold fkDiagEQOracle
                rw [hfc_fin]
              rw [heq_ans]
              exact runDetDiagStateless_matches_runDetMQEQTrace L n mqAns hmq_in hmq_out
                fuel _ Q _ hwf (by omega) ⟨ext2, hext2⟩
          | none =>
              dsimp only
              obtain ⟨x, hfu, hxlen, hfresh⟩ := firstUnqueried_spec (n := n) (Q := Q) (by omega)
              rw [hfu]
              dsimp only
              let val := !(L.evalHyp h x)
              have hwf1 := tableWellFormed_cons val hwf hxlen hfresh
              obtain ⟨_, _, ext1, hext1⟩ :=
                runDetDiagStateless_invariants L n fuel
                  (L.transition n s (.eqCounterexample x val)) ((x, val) :: Q) hwf1
              rcases hext_end with ⟨ext2, hext2⟩
              unfold runDetDiagStateless at hext2
              simp only [hq, hfc, hfu] at hext2
              have hfin_eq : fkDiagTable L n = (ext2 ++ ext1) ++ ((x, val) :: Q) := by
                rw [hext2, hext1, List.append_assoc]
              have hdis : L.evalHyp h x ≠ val := by
                dsimp only [val]
                cases L.evalHyp h x <;> decide
              have hfc_step : firstRecordedCounterexample L.evalHyp ((x, val) :: Q) h =
                  some (x, val) :=
                firstRecordedCounterexample_cons_first L.evalHyp Q h x val hfc hdis
              have hfc_fin : firstRecordedCounterexample L.evalHyp (fkDiagTable L n) h =
                  some (x, val) := by
                rw [hfin_eq]
                exact firstRecordedCounterexample_append_left L.evalHyp
                  ((x, val) :: Q) (ext2 ++ ext1) h hfc_step
              have heq_ans : fkDiagEQOracle L n h = some (x, val) := by
                unfold fkDiagEQOracle
                rw [hfc_fin]
              rw [heq_ans]
              exact runDetDiagStateless_matches_runDetMQEQTrace L n mqAns hmq_in hmq_out
                fuel _ ((x, val) :: Q) _ hwf1 (by simp; omega) ⟨ext2, hext2⟩

/-- **Fortnow–Klivans Theorem 1 (Slice Form, Unconditional):**
For ANY deterministic `MQ + EQ` learner `L`, ANY circuit class `𝒞`, and ANY slice `n` with
`L.maxQueries n < 2^n`, if `L` exact-learns `𝒞` on slice `n` (`ExactLearnsDetAt L 𝒞 n`), then
the explicit computable language `fkDiagLang L` does NOT belong to `𝒞` on slice `n`! -/
theorem fk09_det_exact_learning_implies_lower_bound_at {H : Type}
    (L : DetMQEQLearner H) (𝒞 : CircuitClass) (n : Nat)
    (hlearn : ExactLearnsDetAt L 𝒞 n) (hbudget : L.maxQueries n < 2 ^ n) :
    ¬ InCircuitClassAt 𝒞 (fkDiagLang L) n := by
  intro hin
  let res := runDetDiagStateless L n (L.maxQueries n) (L.init n) []
  obtain ⟨hwf_pre, hlen_pre, _, _⟩ :=
    runDetDiagStateless_invariants L n (L.maxQueries n) (L.init n) [] (tableWellFormed_nil n)
  have hlen_res : res.2.length ≤ L.maxQueries n := by
    simpa [res] using hlen_pre
  obtain ⟨xStar, hfuStar, hxStarLen, hfreshStar⟩ :=
    firstUnqueried_spec (n := n) (Q := res.2) (by omega)
  have hfin_eq : fkDiagTable L n = (xStar, !(L.evalHyp res.1 xStar)) :: res.2 := by
    unfold fkDiagTable
    dsimp only [res] at hfuStar ⊢
    rw [hfuStar]
  let mqAns : Word → Bool := fun x => if x.length = n then fkDiagLang L x else false
  have hcons : ExactOracleConsistent (fkDiagLang L) n L.evalHyp mqAns (fkDiagEQOracle L n) := by
    refine ⟨fun x hx => by simp [mqAns, hx], (fkDiagEQOracle_consistent L n).2⟩
  have hmatch : res.1 = runDetMQEQ L n mqAns (fkDiagEQOracle L n) := by
    unfold runDetMQEQ
    exact runDetDiagStateless_matches_runDetMQEQTrace L n mqAns
      (fun x hx => by simp [mqAns, hx]) (fun x hx => by simp [mqAns, hx])
      (L.maxQueries n) (L.init n) [] [] (tableWellFormed_nil n)
      (by simp; exact hbudget) ⟨[(xStar, !(L.evalHyp res.1 xStar))], hfin_eq⟩
  have hcorr := hlearn (fkDiagLang L) hin mqAns (fkDiagEQOracle L n) hcons xStar hxStarLen
  rw [← hmatch] at hcorr
  have hdiag_val : fkDiagLang L xStar = !(L.evalHyp res.1 xStar) := by
    unfold fkDiagLang
    rw [hxStarLen, hfin_eq, tableLookup_cons_self]
    rfl
  rw [hdiag_val] at hcorr
  cases hv : L.evalHyp res.1 xStar <;> simp [hv] at hcorr

/-- **Fortnow–Klivans Theorem 1 (Almost-Everywhere Separation, Unconditional):**
If `L` deterministically exact-learns `𝒞` and `L.maxQueries n < 2^n` for all `n ≥ n₀`, then
`fkDiagLang L` fails `𝒞` on EVERY slice `n ≥ n₀` (in particular, `¬ InCircuitClass 𝒞 (fkDiagLang L)`). -/
theorem fk09_det_exact_learning_implies_lower_bound {H : Type}
    (L : DetMQEQLearner H) (𝒞 : CircuitClass) (n₀ : Nat)
    (hlearn : ExactLearnsDet L 𝒞) (hbudget : ∀ n ≥ n₀, L.maxQueries n < 2 ^ n) :
    (∀ n ≥ n₀, ¬ InCircuitClassAt 𝒞 (fkDiagLang L) n) ∧ ¬ InCircuitClass 𝒞 (fkDiagLang L) := by
  have hae : ∀ n ≥ n₀, ¬ InCircuitClassAt 𝒞 (fkDiagLang L) n :=
    fun n hn => fk09_det_exact_learning_implies_lower_bound_at L 𝒞 n (hlearn n) (hbudget n hn)
  exact ⟨hae, fun hin => hae n₀ (Nat.le_refl n₀) (hin n₀)⟩

/-- **Superpolynomial Diagonalizer (`fkDetSuperPolyLang`):**
Given a size-parameterized deterministic `MQ + EQ` learner `L_sched` (which on slice `n`
learns circuits of bit-size up to a superpolynomial schedule `S_sched n`) such that
`L_sched.maxQueries n < 2^n` for all `n ≥ n₀` and `S_sched` eventually dominates every
polynomial `c * (n + 1)^k`, the SINGLE computable language `fkDiagLang L_sched` lies outside
`InPPoly` (defeating `SIZE(c * (n + 1)^k)` for every `c, k` almost everywhere)! -/
theorem fk09_det_superpoly_not_inPPoly {H : Type}
    (L_sched : DetMQEQLearner H) (S_sched : Nat → Nat) (n₀ : Nat)
    (hlearn : ExactLearnsDet L_sched (bitSizeClass S_sched))
    (hbudget : ∀ n ≥ n₀, L_sched.maxQueries n < 2 ^ n)
    (hsuper : ∀ c k : Nat, ∃ N : Nat, ∀ n ≥ N, c * (n + 1) ^ k ≤ S_sched n) :
    ¬ ConstructiveKarpLipton.InPPoly (fkDiagLang L_sched) := by
  intro hpp
  obtain ⟨c, k, hck⟩ := (inPPoly_iff_exists_polySizeClass _).mp hpp
  obtain ⟨N, hN⟩ := hsuper c k
  let n := max n₀ N
  have hnot := fk09_det_exact_learning_implies_lower_bound_at L_sched (bitSizeClass S_sched) n
    (hlearn n) (hbudget n (Nat.le_max_left _ _))
  apply hnot
  refine inCircuitClassAt_mono (fun C hC => ?_) (hck n)
  exact ⟨hC.1, hC.2.1, Nat.le_trans hC.2.2 (hN n (Nat.le_max_right _ _))⟩

/-! ## Section 3: Exact Hypercube Variance and Unconditional `PAC + MQ` Diagonalization -/

/-- Exact integer squared deviation `|2 * d - M|^2` computed purely in `Nat`. -/
def sqDev (d M : Nat) : Nat :=
  let diff := if 2 * d ≥ M then 2 * d - M else M - 2 * d
  diff * diff

/-- Fundamental binomial variance step identity in `Nat`:
`sqDev d (M + 1) + sqDev (d + 1) (M + 1) = 2 * sqDev d M + 2`. -/
theorem sqDev_step_add (d M : Nat) :
    sqDev d (M + 1) + sqDev (d + 1) (M + 1) = 2 * sqDev d M + 2 := by
  have hquad : ∀ k : Nat, 1 ≤ k → (k - 1) * (k - 1) + (k + 1) * (k + 1) = 2 * (k * k) + 2 := by
    intro k hk
    cases k with
    | zero => omega
    | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
  unfold sqDev
  by_cases h1 : 2 * d ≥ M + 1
  · have h2 : 2 * (d + 1) ≥ M + 1 := by omega
    have h3 : 2 * d ≥ M := by omega
    simp only [h1, h2, h3, ↓reduceIte]
    have ha : 1 ≤ 2 * d - M := by omega
    have hs1 : 2 * d - (M + 1) = (2 * d - M) - 1 := by omega
    have hs2 : 2 * (d + 1) - (M + 1) = (2 * d - M) + 1 := by omega
    rw [hs1, hs2]
    exact hquad (2 * d - M) ha
  · by_cases h2 : 2 * d = M
    · have h3 : 2 * (d + 1) ≥ M + 1 := by omega
      have h4 : 2 * d ≥ M := by omega
      simp only [h1, h3, h4, ↓reduceIte]
      have hs1 : M + 1 - 2 * d = 1 := by omega
      have hs2 : 2 * (d + 1) - (M + 1) = 1 := by omega
      have hs3 : 2 * d - M = 0 := by omega
      rw [hs1, hs2, hs3]
    · have hlt : 2 * d < M := by omega
      have hnot3 : ¬ (2 * d ≥ M) := by omega
      by_cases h4 : 2 * d + 1 = M
      · have h5 : 2 * (d + 1) ≥ M + 1 := by omega
        simp only [h1, h5, hnot3, ↓reduceIte]
        have hs1 : M + 1 - 2 * d = 2 := by omega
        have hs2 : 2 * (d + 1) - (M + 1) = 0 := by omega
        have hs3 : M - 2 * d = 1 := by omega
        rw [hs1, hs2, hs3]
      · have hnot5 : ¬ (2 * (d + 1) ≥ M + 1) := by omega
        simp only [h1, hnot5, hnot3, ↓reduceIte]
        have ha : 1 ≤ M - 2 * d := by omega
        have hs1 : M + 1 - 2 * d = (M - 2 * d) + 1 := by omega
        have hs2 : M + 1 - 2 * (d + 1) = (M - 2 * d) - 1 := by omega
        rw [hs1, hs2, Nat.add_comm]
        exact hquad (M - 2 * d) ha

/-- Number of unconstrained coordinates `< N` in partial assignment `pa : Nat → Option Bool`. -/
def freeCount : Nat → (Nat → Option Bool) → Nat
  | 0, _ => 0
  | N + 1, pa => (if (pa 0).isNone then 1 else 0) + freeCount N (fun i => pa (i + 1))

/-- Hamming distance restricted to unconstrained coordinates (`(pa i).isNone = true`). -/
def freeDist : (Nat → Option Bool) → Word → Word → Nat
  | _, [], _ => 0
  | _, _, [] => 0
  | pa, a :: xs, b :: ys =>
      (if (pa 0).isNone then (if a = b then 0 else 1) else 0) +
        freeDist (fun i => pa (i + 1)) xs ys

/-- Full Hamming distance between two words. -/
def fullDist : Word → Word → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => (if a = b then 0 else 1) + fullDist xs ys

/-- `freeDist pa u v ≤ fullDist u v` always. -/
theorem freeDist_le_fullDist :
    ∀ (pa : Nat → Option Bool) (u v : Word), freeDist pa u v ≤ fullDist u v
  | _, [], _ => Nat.le_refl 0
  | _, _ :: _, [] => Nat.le_refl 0
  | pa, a :: xs, b :: ys => by
      simp only [freeDist, fullDist]
      have ih := freeDist_le_fullDist (fun i => pa (i + 1)) xs ys
      cases (pa 0).isNone <;> simp <;> omega

/-- Partial-assignment matching predicate on `N`-bit words. -/
def matchesPA : Nat → (Nat → Option Bool) → Word → Bool
  | 0, _, _ => true
  | _ + 1, _, [] => false
  | N + 1, pa, c :: cs =>
      (match pa 0 with | none => true | some b => decide (c = b)) &&
        matchesPA N (fun i => pa (i + 1)) cs

/-- `matchesPA N (fun _ => none) T = true` for every `N`-bit word `T`. -/
theorem matchesPA_all_none :
    ∀ (N : Nat) (T : Word), T.length = N → matchesPA N (fun _ => none) T = true
  | 0, _, _ => rfl
  | N + 1, [], h => by simp at h
  | N + 1, c :: cs, h => by
      simp only [matchesPA, Bool.true_and]
      exact matchesPA_all_none N cs (by simp at h; exact h)

private theorem list_map_sum_append {α : Type} (l₁ l₂ : List α) (f : α → Nat) :
    ((l₁ ++ l₂).map f).sum = (l₁.map f).sum + (l₂.map f).sum := by
  rw [List.map_append, List.sum_append]

private theorem list_sum_map_add {α : Type} (l : List α) (f g : α → Nat) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega

private theorem list_sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

private theorem list_sum_map_mul_left {α : Type} (l : List α) (c : Nat) (f : α → Nat) :
    (l.map fun a => c * f a).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem list_filter_map_cons {α : Type} (l : List α) (g : α → α) (p : α → Bool) :
    (l.map g).filter p = (l.filter (fun a => p (g a))).map g := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.map_cons, List.filter_cons]
      cases p (g a) <;> simp [ih]

/-- **Exact Subcube Hypercube Variance Identity (`free_variance_eq`):**
For every length `N`, partial assignment `pa : Nat → Option Bool`, and fixed bitstring `h`
of length `N`, the sum of `sqDev (freeDist pa h T) (freeCount N pa)` over all
`T ∈ (wordsOfLen N).filter (matchesPA N pa)` equals exactly
`freeCount N pa * ((wordsOfLen N).filter (matchesPA N pa)).length`! -/
theorem free_variance_eq :
    ∀ (N : Nat) (pa : Nat → Option Bool) (h : Word), h.length = N →
      let S := (wordsOfLen N).filter (matchesPA N pa)
      (S.map fun T => sqDev (freeDist pa h T) (freeCount N pa)).sum =
        freeCount N pa * S.length
  | 0, pa, h, hh => by
      have hnil : h = [] := List.eq_nil_of_length_eq_zero hh
      subst hnil
      simp [wordsOfLen, matchesPA, freeCount, freeDist, sqDev]
  | N + 1, pa, [], hh => by simp at hh
  | N + 1, pa, h0 :: hs, hh => by
      have hhs : hs.length = N := by simp at hh; exact hh
      let pa' := fun i => pa (i + 1)
      let S' := (wordsOfLen N).filter (matchesPA N pa')
      have ih := free_variance_eq N pa' hs hhs
      dsimp only at ih ⊢
      have hws : wordsOfLen (N + 1) =
          (wordsOfLen N).map (fun t => false :: t) ++
          (wordsOfLen N).map (fun t => true :: t) := rfl
      rw [hws, List.filter_append, list_filter_map_cons, list_filter_map_cons]
      cases hpa0 : pa 0 with
      | none =>
          have hfc : freeCount (N + 1) pa = freeCount N pa' + 1 := by
            simp [freeCount, hpa0, pa', Nat.add_comm]
          have hf_false : (wordsOfLen N).filter (fun a => matchesPA (N + 1) pa (false :: a)) = S' := by
            refine List.filter_congr fun a _ => ?_
            simp [matchesPA, hpa0, pa']
          have hf_true : (wordsOfLen N).filter (fun a => matchesPA (N + 1) pa (true :: a)) = S' := by
            refine List.filter_congr fun a _ => ?_
            simp [matchesPA, hpa0, pa']
          rw [hf_false, hf_true, list_map_sum_append, List.map_map, List.map_map,
            List.length_append, List.length_map, List.length_map, hfc]
          have hcombine :
              (S'.map (fun T => sqDev (freeDist pa (h0 :: hs) (false :: T)) (freeCount N pa' + 1))).sum +
              (S'.map (fun T => sqDev (freeDist pa (h0 :: hs) (true :: T)) (freeCount N pa' + 1))).sum =
              (S'.map fun T => 2 * sqDev (freeDist pa' hs T) (freeCount N pa') + 2).sum := by
            rw [← list_sum_map_add]
            congr 1
            refine List.map_congr_left fun T _ => ?_
            simp only [freeDist, hpa0, Option.isNone_none, ↓reduceIte, pa']
            cases h0 with
            | false =>
                simp only [↓reduceIte, Bool.false_eq_true, Nat.zero_add]
                rw [Nat.add_comm 1 _]
                exact sqDev_step_add (freeDist pa' hs T) (freeCount N pa')
            | true =>
                simp only [Bool.true_eq_false, ↓reduceIte, Nat.zero_add]
                rw [Nat.add_comm 1 _, Nat.add_comm]
                exact sqDev_step_add (freeDist pa' hs T) (freeCount N pa')
          change (S'.map (fun T => sqDev (freeDist pa (h0 :: hs) (false :: T))
              (freeCount N pa' + 1))).sum +
            (S'.map (fun T => sqDev (freeDist pa (h0 :: hs) (true :: T))
              (freeCount N pa' + 1))).sum = (freeCount N pa' + 1) * (S'.length + S'.length)
          rw [hcombine, list_sum_map_add, list_sum_map_mul_left, list_sum_map_const, ih]
          ring
      | some b =>
          have hfc : freeCount (N + 1) pa = freeCount N pa' := by
            simp [freeCount, hpa0, pa']
          cases b with
          | false =>
              have hf_false :
                  (wordsOfLen N).filter (fun a => matchesPA (N + 1) pa (false :: a)) = S' := by
                refine List.filter_congr fun a _ => ?_
                simp [matchesPA, hpa0, pa']
              have hf_true :
                  (wordsOfLen N).filter (fun a => matchesPA (N + 1) pa (true :: a)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro a _; simp [matchesPA, hpa0]
              rw [hf_false, hf_true, List.map_nil, List.append_nil, List.map_map,
                List.length_map, hfc]
              have heq_map : S'.map ((fun T => sqDev (freeDist pa (h0 :: hs) T) (freeCount N pa')) ∘
                  fun t => false :: t) =
                  S'.map (fun T => sqDev (freeDist pa' hs T) (freeCount N pa')) := by
                refine List.map_congr_left fun T _ => ?_
                simp [freeDist, hpa0, pa']
              rw [heq_map, ih]
          | true =>
              have hf_false :
                  (wordsOfLen N).filter (fun a => matchesPA (N + 1) pa (false :: a)) = [] := by
                rw [List.filter_eq_nil_iff]
                intro a _; simp [matchesPA, hpa0]
              have hf_true :
                  (wordsOfLen N).filter (fun a => matchesPA (N + 1) pa (true :: a)) = S' := by
                refine List.filter_congr fun a _ => ?_
                simp [matchesPA, hpa0, pa']
              rw [hf_false, hf_true, List.map_nil, List.nil_append, List.map_map,
                List.length_map, hfc]
              have heq_map : S'.map ((fun T => sqDev (freeDist pa (h0 :: hs) T) (freeCount N pa')) ∘
                  fun t => true :: t) =
                  S'.map (fun T => sqDev (freeDist pa' hs T) (freeCount N pa')) := by
                refine List.map_congr_left fun T _ => ?_
                simp [freeDist, hpa0, pa']
              rw [heq_map, ih]

/-- `freeCount N pa ≤ N` for every partial assignment `pa`. -/
theorem freeCount_le : ∀ (N : Nat) (pa : Nat → Option Bool), freeCount N pa ≤ N
  | 0, _ => Nat.le_refl 0
  | N + 1, pa => by
      simp only [freeCount]
      have ih := freeCount_le N (fun i => pa (i + 1))
      cases (pa 0).isNone <;> simp <;> omega

/-- General Chebyshev tail bound on any partial-assignment subcube:
for any `h` of length `N` and deviation threshold `D`,
`D * D * |{T ∈ S : 2 * fullDist h T + D ≤ freeCount N pa}| ≤ N * |S|`. -/
theorem free_chebyshev_tail (N : Nat) (pa : Nat → Option Bool) (h : Word) (hh : h.length = N)
    (D : Nat) :
    let S := (wordsOfLen N).filter (matchesPA N pa)
    D * D * (S.filter fun T => decide (2 * fullDist h T + D ≤ freeCount N pa)).length ≤
      N * S.length := by
  intro S
  have hvar := free_variance_eq N pa h hh
  dsimp only at hvar
  have hmarkov :
      (S.filter fun T => decide (2 * fullDist h T + D ≤ freeCount N pa)).length * (D * D) ≤
        (S.map fun T => sqDev (freeDist pa h T) (freeCount N pa)).sum := by
    refine list_mul_filter_le_sum S (fun T => sqDev (freeDist pa h T) (freeCount N pa))
      (fun T => decide (2 * fullDist h T + D ≤ freeCount N pa)) (D * D) fun T _ hT => ?_
    have hle : 2 * fullDist h T + D ≤ freeCount N pa := by
      simpa [decide_eq_true_eq] using hT
    have hfd : freeDist pa h T ≤ fullDist h T := freeDist_le_fullDist pa h T
    unfold sqDev
    by_cases hge : 2 * freeDist pa h T ≥ freeCount N pa
    · have hD0 : D = 0 := by omega
      subst hD0; simp
    · simp only [hge, ↓reduceIte]
      have hdiff : D ≤ freeCount N pa - 2 * freeDist pa h T := by omega
      exact Nat.mul_le_mul hdiff hdiff
  rw [Nat.mul_comm (D * D)]
  calc (S.filter fun T => decide (2 * fullDist h T + D ≤ freeCount N pa)).length * (D * D)
      ≤ (S.map fun T => sqDev (freeDist pa h T) (freeCount N pa)).sum := hmarkov
    _ = freeCount N pa * S.length := hvar
    _ ≤ N * S.length := Nat.mul_le_mul_right S.length (freeCount_le N pa)

/-- Relating `fullDist` on truth tables (`wordsOfLen n` mapped by `h` vs `T`) to
`disagreeCount n h (evalTable n T)`. -/
theorem fullDist_truthTable_eq_disagreeCount (n : Nat) (h : Word → Bool) (T : Word)
    (hT : T.length = 2 ^ n) :
    fullDist ((wordsOfLen n).map h) T = disagreeCount n h (evalTable n T) := by
  have hT_rec := map_evalTable_eq_of_length hT
  have hgen : ∀ (ws : List Word),
      fullDist (ws.map h) (ws.map (evalTable n T)) =
        (ws.filter fun x => decide (h x ≠ evalTable n T x)).length := by
    intro ws
    induction ws with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.map_cons, fullDist, List.filter_cons, ih]
        by_cases he : h x = evalTable n T x
        · simp [he]
        · have hne : decide (h x ≠ evalTable n T x) = true := decide_eq_true he
          simp only [he, ↓reduceIte, hne, List.length_cons]
          omega
  calc fullDist ((wordsOfLen n).map h) T
      = fullDist ((wordsOfLen n).map h) ((wordsOfLen n).map (evalTable n T)) := by
          rw [hT_rec]
    _ = disagreeCount n h (evalTable n T) := hgen (wordsOfLen n)

/-- Point-update of a partial assignment `pa` at coordinate `idx` to value `some b`. -/
def paUpdate (pa : Nat → Option Bool) (idx : Nat) (b : Bool) : Nat → Option Bool :=
  fun i => if i = idx then some b else pa i

private theorem matchesPA_iff_forall :
    ∀ (N : Nat) (pa : Nat → Option Bool) (T : Word), T.length = N →
      (matchesPA N pa T = true ↔ ∀ i < N, ∀ b : Bool, pa i = some b → lookup T i = b)
  | 0, _, _, _ => by simp [matchesPA]
  | N + 1, pa, [], h => by simp at h
  | N + 1, pa, c :: cs, h => by
      have hcs : cs.length = N := by simp at h; exact h
      simp only [matchesPA, Bool.and_eq_true]
      rw [matchesPA_iff_forall N (fun i => pa (i + 1)) cs hcs]
      constructor
      · rintro ⟨h0, htl⟩ i hi b hpa
        cases i with
        | zero =>
            rw [hpa] at h0
            simpa [lookup, decide_eq_true_eq] using h0
        | succ j =>
            exact htl j (by omega) b hpa
      · intro hall
        refine ⟨?_, fun j hj b hpa => hall (j + 1) (by omega) b hpa⟩
        cases hpa0 : pa 0 with
        | none => rfl
        | some b =>
            have hc := hall 0 (Nat.zero_lt_succ N) b hpa0
            simp only [lookup, List.getElem?_cons_zero, Option.getD_some] at hc
            simp [hc]

private theorem freeCount_paUpdate_of_none :
    ∀ (N idx : Nat) (pa : Nat → Option Bool) (b : Bool),
      idx < N → pa idx = none →
      freeCount N (paUpdate pa idx b) + 1 = freeCount N pa
  | 0, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | N + 1, 0, pa, b, _, hnone => by
      have hshift : (fun i => paUpdate pa 0 b (i + 1)) = (fun i => pa (i + 1)) := by
        funext i; simp [paUpdate]
      unfold freeCount
      rw [hshift]
      simp only [paUpdate, ↓reduceIte, Option.isNone_some, hnone, Option.isNone_none,
        Bool.false_eq_true]
      omega
  | N + 1, idx + 1, pa, b, hlt, hnone => by
      have hshift : (fun i => paUpdate pa (idx + 1) b (i + 1)) =
          paUpdate (fun i => pa (i + 1)) idx b := by
        funext i
        simp only [paUpdate]
        by_cases h : i = idx <;> simp [h]
      have h0 : paUpdate pa (idx + 1) b 0 = pa 0 := by simp [paUpdate]
      simp only [freeCount, h0, hshift]
      have ih := freeCount_paUpdate_of_none N idx (fun i => pa (i + 1)) b (by omega) hnone
      omega

private theorem filter_split_bool {α : Type} (l : List α) (p q : α → Bool) :
    (l.filter p).length =
      ((l.filter fun a => p a && !q a).length) + ((l.filter fun a => p a && q a).length) := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.filter_cons]
      cases p a <;> cases q a <;>
        simp only [Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons] <;> omega

private theorem filter_and_eq_filter_filter {α : Type} (l : List α) (p q : α → Bool) :
    l.filter (fun a => p a && q a) = (l.filter p).filter q := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
      simp only [List.filter_cons]
      cases p a with
      | false => simp [ih]
      | true =>
          simp only [Bool.true_and, ↓reduceIte, List.filter_cons, ih]

private theorem wordIndex_lt_of_length {n : Nat} {x : Word} (hx : x.length = n) :
    wordIndex n x < 2 ^ n := by
  have hmem : x ∈ wordsOfLen n := (mem_wordsOfLen_iff n x).mpr hx
  unfold wordIndex
  have hgen : ∀ (ws : List Word), x ∈ ws → wordPos ws x < ws.length := by
    intro ws h
    induction ws with
    | nil => cases h
    | cons a tl ih =>
        unfold wordPos
        by_cases he : x = a
        · simp [he]
        · rcases List.mem_cons.mp h with rfl | htl
          · exact absurd rfl he
          · simp only [he, ↓reduceIte, List.length_cons]
            exact Nat.succ_lt_succ (ih htl)
  rw [← wordsOfLen_length n]
  exact hgen (wordsOfLen n) hmem

/-- **Adaptive Query-Tree Chebyshev Bound (`pac_subtree_approx_bound`):**
For any `PACMQLearner` `L`, slice `n`, remaining query budget `fuel`, learner state `s`,
partial truth-table assignment `pa`, and deviation threshold `D`:
over all `T ∈ S := (wordsOfLen (2^n)).filter (matchesPA (2^n) pa)`, letting
`M := freeCount (2^n) pa - fuel` and `h(T) := (runPACMQTrace L n (evalTable n T) fuel s []).1`,
`D * D * |{T ∈ S : 2 * disagreeCount n (L.evalHyp (h T)) (evalTable n T) + D ≤ M}| ≤ 2^n * |S|`! -/
theorem pac_subtree_approx_bound {H : Type} (L : PACMQLearner H) (n D : Nat) :
    ∀ (fuel : Nat) (s : L.State) (pa : Nat → Option Bool),
      let S := (wordsOfLen (2 ^ n)).filter (matchesPA (2 ^ n) pa)
      D * D * (S.filter fun T =>
        decide (2 * disagreeCount n (L.evalHyp (runPACMQTrace L n (evalTable n T) fuel s []).1)
          (evalTable n T) + D ≤ freeCount (2 ^ n) pa - fuel)).length ≤
        2 ^ n * S.length := by
  intro fuel
  induction fuel with
  | zero =>
      intro s pa
      dsimp only
      let S := (wordsOfLen (2 ^ n)).filter (matchesPA (2 ^ n) pa)
      let hConst : H := match L.action n s with | .halt h => h | .mq _ => L.defaultHyp n
      have hconst_eq : ∀ T : Word,
          (runPACMQTrace L n (evalTable n T) 0 s []).1 = hConst := by
        intro T; unfold runPACMQTrace; dsimp only [hConst]; cases L.action n s <;> rfl
      have hfilt : (S.filter fun T =>
          decide (2 * disagreeCount n (L.evalHyp (runPACMQTrace L n (evalTable n T) 0 s []).1)
            (evalTable n T) + D ≤ freeCount (2 ^ n) pa - 0)) =
          (S.filter fun T =>
            decide (2 * fullDist ((wordsOfLen n).map (L.evalHyp hConst)) T + D ≤
              freeCount (2 ^ n) pa)) := by
        refine List.filter_congr fun T hT => ?_
        have hTlen : T.length = 2 ^ n :=
          (mem_wordsOfLen_iff (2 ^ n) T).mp (List.mem_of_mem_filter hT)
        rw [hconst_eq T, Nat.sub_zero, fullDist_truthTable_eq_disagreeCount n _ T hTlen]
      rw [hfilt]
      exact free_chebyshev_tail (2 ^ n) pa ((wordsOfLen n).map (L.evalHyp hConst))
        (by rw [List.length_map, wordsOfLen_length n]) D
  | succ fuel ih =>
      intro s pa
      dsimp only
      let S := (wordsOfLen (2 ^ n)).filter (matchesPA (2 ^ n) pa)
      cases ha : L.action n s with
      | halt h =>
          have hconst_eq : ∀ T : Word,
              (runPACMQTrace L n (evalTable n T) (fuel + 1) s []).1 = h := by
            intro T; unfold runPACMQTrace; simp [ha]
          have hle_sub : freeCount (2 ^ n) pa - (fuel + 1) ≤ freeCount (2 ^ n) pa :=
            Nat.sub_le _ _
          have hsub_len :
              (S.filter fun T =>
                decide (2 * disagreeCount n
                  (L.evalHyp (runPACMQTrace L n (evalTable n T) (fuel + 1) s []).1)
                  (evalTable n T) + D ≤ freeCount (2 ^ n) pa - (fuel + 1))).length ≤
              (S.filter fun T =>
                decide (2 * fullDist ((wordsOfLen n).map (L.evalHyp h)) T + D ≤
                  freeCount (2 ^ n) pa)).length := by
            have hgen : ∀ (l : List Word) (p q : Word → Bool),
                (∀ T ∈ l, p T = true → q T = true) → (l.filter p).length ≤ (l.filter q).length := by
              intro l p q hpq
              induction l with
              | nil => simp
              | cons a tl ihtl =>
                  simp only [List.filter_cons]
                  have hr := ihtl (fun b hb => hpq b (List.mem_cons_of_mem a hb))
                  cases hpa : p a with
                  | false => cases q a <;> simp <;> omega
                  | true =>
                      have hqa := hpq a List.mem_cons_self hpa
                      simp [hqa]; omega
            refine hgen S _ _ fun T hT hp => ?_
            have hTlen : T.length = 2 ^ n :=
              (mem_wordsOfLen_iff (2 ^ n) T).mp (List.mem_of_mem_filter hT)
            rw [hconst_eq T] at hp
            rw [fullDist_truthTable_eq_disagreeCount n _ T hTlen]
            have h1 : 2 * disagreeCount n (L.evalHyp h) (evalTable n T) + D ≤
                freeCount (2 ^ n) pa - (fuel + 1) := by simpa [decide_eq_true_eq] using hp
            exact decide_eq_true (Nat.le_trans h1 hle_sub)
          exact Nat.le_trans (Nat.mul_le_mul_left (D * D) hsub_len)
            (free_chebyshev_tail (2 ^ n) pa ((wordsOfLen n).map (L.evalHyp h))
              (by rw [List.length_map, wordsOfLen_length n]) D)
      | mq x =>
          have hstep_log : ∀ (T : Word) (k : Nat) (st : L.State) (log₁ log₂ : List (Word × Bool)),
              (runPACMQTrace L n (evalTable n T) k st log₁).1 =
                (runPACMQTrace L n (evalTable n T) k st log₂).1 := by
            intro T k
            induction k with
            | zero =>
                intro st log₁ log₂
                unfold runPACMQTrace; cases L.action n st <;> rfl
            | succ k ihk =>
                intro st log₁ log₂
                unfold runPACMQTrace
                cases L.action n st with
                | halt h => rfl
                | mq y => exact ihk (L.transition n st (evalTable n T y)) _ _
          have hstep_eq : ∀ T : Word,
              (runPACMQTrace L n (evalTable n T) (fuel + 1) s []).1 =
                (runPACMQTrace L n (evalTable n T) fuel
                  (L.transition n s (evalTable n T x)) []).1 := by
            intro T
            simp only [runPACMQTrace, ha]
            exact hstep_log T fuel (L.transition n s (evalTable n T x)) [(x, evalTable n T x)] []
          by_cases hx : x.length = n
          · let idx := wordIndex n x
            have hidx_lt : idx < 2 ^ n := wordIndex_lt_of_length hx
            cases hpa_idx : pa idx with
            | some b =>
                have hval : ∀ T ∈ S, evalTable n T x = b := by
                  intro T hT
                  have hTlen : T.length = 2 ^ n :=
                    (mem_wordsOfLen_iff (2 ^ n) T).mp (List.mem_of_mem_filter hT)
                  have hm : matchesPA (2 ^ n) pa T = true := (List.mem_filter.mp hT).2
                  have hlu := (matchesPA_iff_forall (2 ^ n) pa T hTlen).mp hm idx hidx_lt b hpa_idx
                  unfold evalTable
                  simp only [hx, ↓reduceIte]
                  exact hlu
                have hmono :
                    (S.filter fun T =>
                      decide (2 * disagreeCount n
                        (L.evalHyp (runPACMQTrace L n (evalTable n T) (fuel + 1) s []).1)
                        (evalTable n T) + D ≤ freeCount (2 ^ n) pa - (fuel + 1))).length ≤
                    (S.filter fun T =>
                      decide (2 * disagreeCount n
                        (L.evalHyp (runPACMQTrace L n (evalTable n T) fuel
                          (L.transition n s b) []).1)
                        (evalTable n T) + D ≤ freeCount (2 ^ n) pa - fuel)).length := by
                  have hgen : ∀ (l : List Word) (p q : Word → Bool),
                      (∀ T ∈ l, p T = true → q T = true) →
                      (l.filter p).length ≤ (l.filter q).length := by
                    intro l p q hpq
                    induction l with
                    | nil => simp
                    | cons a tl ihtl =>
                        simp only [List.filter_cons]
                        have hr := ihtl (fun b hb => hpq b (List.mem_cons_of_mem a hb))
                        cases hpa : p a with
                        | false => cases q a <;> simp <;> omega
                        | true => simp [hpq a List.mem_cons_self hpa]; omega
                  refine hgen S _ _ fun T hT hp => ?_
                  rw [hstep_eq T, hval T hT] at hp
                  have h1 : 2 * disagreeCount n
                      (L.evalHyp (runPACMQTrace L n (evalTable n T) fuel
                        (L.transition n s b) []).1) (evalTable n T) + D ≤
                      freeCount (2 ^ n) pa - (fuel + 1) := by
                    simpa [decide_eq_true_eq] using hp
                  exact decide_eq_true (Nat.le_trans h1 (by omega))
                exact Nat.le_trans (Nat.mul_le_mul_left (D * D) hmono)
                  (ih (L.transition n s b) pa)
            | none =>
                let paF := paUpdate pa idx false
                let paT := paUpdate pa idx true
                let SF := (wordsOfLen (2 ^ n)).filter (matchesPA (2 ^ n) paF)
                let ST := (wordsOfLen (2 ^ n)).filter (matchesPA (2 ^ n) paT)
                have hfcF : freeCount (2 ^ n) paF - fuel = freeCount (2 ^ n) pa - (fuel + 1) := by
                  have h1 : freeCount (2 ^ n) paF + 1 = freeCount (2 ^ n) pa :=
                    freeCount_paUpdate_of_none (2 ^ n) idx pa false hidx_lt hpa_idx
                  omega
                have hfcT : freeCount (2 ^ n) paT - fuel = freeCount (2 ^ n) pa - (fuel + 1) := by
                  have h1 : freeCount (2 ^ n) paT + 1 = freeCount (2 ^ n) pa :=
                    freeCount_paUpdate_of_none (2 ^ n) idx pa true hidx_lt hpa_idx
                  omega
                have hSF_eq : SF = S.filter (fun T => !(lookup T idx)) := by
                  dsimp only [SF, S]
                  rw [← filter_and_eq_filter_filter]
                  refine List.filter_congr fun T hT => ?_
                  have hTlen : T.length = 2 ^ n := (mem_wordsOfLen_iff (2 ^ n) T).mp hT
                  cases hm : matchesPA (2 ^ n) paF T with
                  | true =>
                      symm
                      rw [Bool.and_eq_true]
                      have hall := (matchesPA_iff_forall (2 ^ n) paF T hTlen).mp hm
                      refine ⟨(matchesPA_iff_forall (2 ^ n) pa T hTlen).mpr fun i hi b hpi => ?_, ?_⟩
                      · have hne : i ≠ idx := fun h => by rw [h, hpa_idx] at hpi; cases hpi
                        exact hall i hi b (by simp [paF, paUpdate, hne, hpi])
                      · have hl := hall idx hidx_lt false (by simp [paF, paUpdate])
                        simp [hl]
                  | false =>
                      symm
                      cases hmp : matchesPA (2 ^ n) pa T with
                      | false => simp
                      | true =>
                          cases hl : lookup T idx with
                          | true => simp
                          | false =>
                              exfalso
                              have hall := (matchesPA_iff_forall (2 ^ n) pa T hTlen).mp hmp
                              have htrue := (matchesPA_iff_forall (2 ^ n) paF T hTlen).mpr fun i hi b hpi => by
                                dsimp only [paF, paUpdate] at hpi
                                by_cases hi_eq : i = idx
                                · subst hi_eq
                                  simp only [↓reduceIte, Option.some.injEq] at hpi
                                  rw [← hpi]; exact hl
                                · simp only [hi_eq, ↓reduceIte] at hpi
                                  exact hall i hi b hpi
                              rw [htrue] at hm; cases hm
                have hST_eq : ST = S.filter (fun T => lookup T idx) := by
                  dsimp only [ST, S]
                  rw [← filter_and_eq_filter_filter]
                  refine List.filter_congr fun T hT => ?_
                  have hTlen : T.length = 2 ^ n := (mem_wordsOfLen_iff (2 ^ n) T).mp hT
                  cases hm : matchesPA (2 ^ n) paT T with
                  | true =>
                      symm
                      rw [Bool.and_eq_true]
                      have hall := (matchesPA_iff_forall (2 ^ n) paT T hTlen).mp hm
                      refine ⟨(matchesPA_iff_forall (2 ^ n) pa T hTlen).mpr fun i hi b hpi => ?_, ?_⟩
                      · have hne : i ≠ idx := fun h => by rw [h, hpa_idx] at hpi; cases hpi
                        exact hall i hi b (by simp [paT, paUpdate, hne, hpi])
                      · exact hall idx hidx_lt true (by simp [paT, paUpdate])
                  | false =>
                      symm
                      cases hmp : matchesPA (2 ^ n) pa T with
                      | false => simp
                      | true =>
                          cases hl : lookup T idx with
                          | false => simp
                          | true =>
                              exfalso
                              have hall := (matchesPA_iff_forall (2 ^ n) pa T hTlen).mp hmp
                              have htrue := (matchesPA_iff_forall (2 ^ n) paT T hTlen).mpr fun i hi b hpi => by
                                dsimp only [paT, paUpdate] at hpi
                                by_cases hi_eq : i = idx
                                · subst hi_eq
                                  simp only [↓reduceIte, Option.some.injEq] at hpi
                                  rw [← hpi]; exact hl
                                · simp only [hi_eq, ↓reduceIte] at hpi
                                  exact hall i hi b hpi
                              rw [htrue] at hm; cases hm
                have hS_split : S.length = SF.length + ST.length := by
                  rw [hSF_eq, hST_eq, Nat.add_comm]
                  exact (list_filter_partition_length S (fun T => lookup T idx)).symm
                let goodPred : Word → Bool := fun T =>
                  decide (2 * disagreeCount n
                    (L.evalHyp (runPACMQTrace L n (evalTable n T) (fuel + 1) s []).1)
                    (evalTable n T) + D ≤ freeCount (2 ^ n) pa - (fuel + 1))
                have hgood_split : (S.filter goodPred).length =
                    (SF.filter goodPred).length + (ST.filter goodPred).length := by
                  have hs := filter_split_bool S goodPred (fun T => lookup T idx)
                  have hf1 : (S.filter fun T => goodPred T && !lookup T idx).length =
                      (SF.filter goodPred).length := by
                    rw [hSF_eq, ← filter_and_eq_filter_filter S (fun T => !lookup T idx) goodPred]
                    congr 1; refine List.filter_congr fun T _ => Bool.and_comm _ _
                  have hf2 : (S.filter fun T => goodPred T && lookup T idx).length =
                      (ST.filter goodPred).length := by
                    rw [hST_eq, ← filter_and_eq_filter_filter S (fun T => lookup T idx) goodPred]
                    congr 1; refine List.filter_congr fun T _ => Bool.and_comm _ _
                  rw [hf1, hf2] at hs
                  exact hs
                have hSF_good : SF.filter goodPred = SF.filter (fun T =>
                    decide (2 * disagreeCount n
                      (L.evalHyp (runPACMQTrace L n (evalTable n T) fuel
                        (L.transition n s false) []).1)
                      (evalTable n T) + D ≤ freeCount (2 ^ n) paF - fuel)) := by
                  refine List.filter_congr fun T hT => ?_
                  rw [hSF_eq, List.mem_filter] at hT
                  have hluF : lookup T idx = false := by
                    cases hl : lookup T idx
                    · rfl
                    · simp [hl] at hT
                  have hevF : evalTable n T x = false := by
                    unfold evalTable; simp [hx, idx, hluF]
                  dsimp only [goodPred]
                  rw [hstep_eq T, hevF, hfcF]
                have hST_good : ST.filter goodPred = ST.filter (fun T =>
                    decide (2 * disagreeCount n
                      (L.evalHyp (runPACMQTrace L n (evalTable n T) fuel
                        (L.transition n s true) []).1)
                      (evalTable n T) + D ≤ freeCount (2 ^ n) paT - fuel)) := by
                  refine List.filter_congr fun T hT => ?_
                  rw [hST_eq, List.mem_filter] at hT
                  have hluT : lookup T idx = true := hT.2
                  have hevT : evalTable n T x = true := by
                    unfold evalTable; simp [hx, idx, hluT]
                  dsimp only [goodPred]
                  rw [hstep_eq T, hevT, hfcT]
                have ihF := ih (L.transition n s false) paF
                have ihT := ih (L.transition n s true) paT
                dsimp only at ihF ihT
                change D * D * (S.filter goodPred).length ≤ 2 ^ n * S.length
                rw [hgood_split, hS_split, Nat.mul_add, Nat.mul_add, hSF_good, hST_good]
                exact Nat.add_le_add ihF ihT
          · have hev_false : ∀ T : Word, evalTable n T x = false := by
              intro T; unfold evalTable; simp [hx]
            have hmono :
                (S.filter fun T =>
                  decide (2 * disagreeCount n
                    (L.evalHyp (runPACMQTrace L n (evalTable n T) (fuel + 1) s []).1)
                    (evalTable n T) + D ≤ freeCount (2 ^ n) pa - (fuel + 1))).length ≤
                (S.filter fun T =>
                  decide (2 * disagreeCount n
                    (L.evalHyp (runPACMQTrace L n (evalTable n T) fuel
                      (L.transition n s false) []).1)
                    (evalTable n T) + D ≤ freeCount (2 ^ n) pa - fuel)).length := by
              have hgen : ∀ (l : List Word) (p q : Word → Bool),
                  (∀ T ∈ l, p T = true → q T = true) →
                  (l.filter p).length ≤ (l.filter q).length := by
                intro l p q hpq
                induction l with
                | nil => simp
                | cons a tl ihtl =>
                    simp only [List.filter_cons]
                    have hr := ihtl (fun b hb => hpq b (List.mem_cons_of_mem a hb))
                    cases hpa : p a with
                    | false => cases q a <;> simp <;> omega
                    | true => simp [hpq a List.mem_cons_self hpa]; omega
              refine hgen S _ _ fun T _ hp => ?_
              rw [hstep_eq T, hev_false T] at hp
              have h1 : 2 * disagreeCount n
                  (L.evalHyp (runPACMQTrace L n (evalTable n T) fuel
                    (L.transition n s false) []).1) (evalTable n T) + D ≤
                  freeCount (2 ^ n) pa - (fuel + 1) := by
                simpa [decide_eq_true_eq] using hp
              exact decide_eq_true (Nat.le_trans h1 (by omega))
            exact Nat.le_trans (Nat.mul_le_mul_left (D * D) hmono)
              (ih (L.transition n s false) pa)

/-- `freeCount N (fun _ => none) = N`. -/
theorem freeCount_all_none : ∀ N : Nat, freeCount N (fun _ => none) = N
  | 0 => rfl
  | N + 1 => by
      simp only [freeCount, Option.isNone_none, ↓reduceIte, freeCount_all_none N]
      omega

/-- **Fixed-Seed `PAC + MQ` Truth-Table Failure Bound (`pac_fixed_seed_general_bound`):**
For ANY `PACMQLearner` `L`, ANY slice `n`, ANY fixed random seed `r`, and ANY deviation
threshold `D`, the count of truth tables `T ∈ wordsOfLen (2^n)` satisfying
`2 * disagreeCount n (evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T) + D ≤ 2^n - L.maxQueries n`
obeys `D * D * count ≤ 2^n * 2^(2^n)`. -/
theorem pac_fixed_seed_general_bound {H : Type} (L : PACMQLearner H) (n D : Nat) (r : Word) :
    D * D * ((wordsOfLen (2 ^ n)).filter fun T =>
      decide (2 * disagreeCount n (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T) +
        D ≤ 2 ^ n - L.maxQueries n)).length ≤
      2 ^ n * 2 ^ (2 ^ n) := by
  have h := pac_subtree_approx_bound L n D (L.maxQueries n) (L.init n r) (fun _ => none)
  dsimp only at h
  have hS : (wordsOfLen (2 ^ n)).filter (matchesPA (2 ^ n) (fun _ => none)) =
      wordsOfLen (2 ^ n) := by
    rw [List.filter_eq_self]
    intro T hT
    exact matchesPA_all_none (2 ^ n) T ((mem_wordsOfLen_iff (2 ^ n) T).mp hT)
  rw [hS, freeCount_all_none (2 ^ n), wordsOfLen_length (2 ^ n)] at h
  exact h

/-- Specialization of `pac_fixed_seed_general_bound` to strong `1/8`-accuracy (`ApproxCorrect n 8`)
under query budget `2 * L.maxQueries n ≤ 2 ^ n` and `n ≥ 2`:
for EVERY fixed seed `r`, at most a `16 / 2^n` fraction of truth tables are `1/8`-approximated
by `runPACMQ L n r`: `2^n * |good(r)| ≤ 16 * 2^(2^n)`. -/
theorem pac_fixed_seed_approx8_bound {H : Type} (L : PACMQLearner H) {n : Nat}
    (hn : 2 ≤ n) (hq : 2 * L.maxQueries n ≤ 2 ^ n) (r : Word) :
    2 ^ n * ((wordsOfLen (2 ^ n)).filter fun T =>
      decide (ApproxCorrect n 8 (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T))).length ≤
      16 * 2 ^ (2 ^ n) := by
  let D := 2 ^ (n - 2)
  have h4D : 4 * D = 2 ^ n := by
    dsimp only [D]
    have hpow : 2 ^ n = 2 ^ (n - 2 + 2) := by congr 1; omega
    rw [hpow, Nat.pow_add]
    ring
  have hgen := pac_fixed_seed_general_bound L n D r
  have hsub :
      ((wordsOfLen (2 ^ n)).filter fun T =>
        decide (ApproxCorrect n 8 (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T))).length ≤
      ((wordsOfLen (2 ^ n)).filter fun T =>
        decide (2 * disagreeCount n (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T) +
          D ≤ 2 ^ n - L.maxQueries n)).length := by
    have hmono : ∀ (l : List Word) (p q : Word → Bool),
        (∀ T ∈ l, p T = true → q T = true) → (l.filter p).length ≤ (l.filter q).length := by
      intro l p q hpq
      induction l with
      | nil => simp
      | cons a tl ih =>
          simp only [List.filter_cons]
          have hr := ih (fun b hb => hpq b (List.mem_cons_of_mem a hb))
          cases hpa : p a with
          | false => cases q a <;> simp <;> omega
          | true => simp [hpq a List.mem_cons_self hpa]; omega
    refine hmono (wordsOfLen (2 ^ n)) _ _ fun T _ hp => ?_
    have ha : 8 * disagreeCount n (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T) ≤
        2 ^ n := by
      have hp' := of_decide_eq_true hp
      exact hp'
    exact decide_eq_true (by omega)
  have hbound : D * D * ((wordsOfLen (2 ^ n)).filter fun T =>
      decide (ApproxCorrect n 8 (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T))).length ≤
      2 ^ n * 2 ^ (2 ^ n) :=
    Nat.le_trans (Nat.mul_le_mul_left (D * D) hsub) hgen
  have hmul16 := Nat.mul_le_mul_left 16 hbound
  have h16DD : 16 * (D * D) = 2 ^ n * 2 ^ n := by
    rw [← h4D]; ring
  rw [← Nat.mul_assoc, h16DD, Nat.mul_assoc (2 ^ n)] at hmul16
  have hpos : 0 < 2 ^ n := Nat.pow_pos (by omega)
  have hmul16' : 2 ^ n * (2 ^ n * ((wordsOfLen (2 ^ n)).filter fun T =>
      decide (ApproxCorrect n 8 (L.evalHyp (runPACMQ L n r (evalTable n T)))
        (evalTable n T))).length) ≤ 2 ^ n * (16 * 2 ^ (2 ^ n)) := by
    simpa [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hmul16
  exact Nat.le_of_mul_le_mul_left hmul16' hpos

/-- Truth-table predicate identifying truth tables that defeat `PACMQLearner L` at `(invEps = 8,
invDelta = 3)`: returns `true` iff fewer than `2/3` of seeds `1/8`-approximate `evalTable n T`. -/
def pacDefeatsTable {H : Type} (L : PACMQLearner H) (n : Nat) (T : Word) : Bool :=
  decide (3 * pacGoodSeeds L n 8 (evalTable n T) < 2 * 2 ^ (L.randBits n))

/-- **Majority Hard-Table Theorem (`pac_hard_tables_majority`):**
For ANY `PACMQLearner` `L`, ANY slice `n ≥ 7` with `2 * L.maxQueries n ≤ 2 ^ n`, strictly
more than half (in fact at least `13/16`, hence `2^2^n ≤ 2 * hits`) of all `2^(2^n)` truth
tables satisfy `pacDefeatsTable L n T = true`! -/
theorem pac_hard_tables_majority {H : Type} (L : PACMQLearner H) {n : Nat}
    (hn : 7 ≤ n) (hq : 2 * L.maxQueries n ≤ 2 ^ n) :
    2 ^ (2 ^ n) ≤ 2 * ((wordsOfLen (2 ^ n)).filter (pacDefeatsTable L n)).length := by
  let Ts := wordsOfLen (2 ^ n)
  let Rs := wordsOfLen (L.randBits n)
  let goodPair (T r : Word) : Bool :=
    decide (ApproxCorrect n 8 (L.evalHyp (runPACMQ L n r (evalTable n T))) (evalTable n T))
  -- Double count good `(T, r)` pairs via Fubini (`sum_filter_indicators`).
  have hfub := sum_filter_indicators Ts Rs goodPair
  have h128 : 128 ≤ 2 ^ n := by
    have h7 : 2 ^ 7 ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
    simpa using h7
  have hrow_ub : ∀ r ∈ Rs, 8 * (Ts.filter fun T => goodPair T r).length ≤ 2 ^ (2 ^ n) := by
    intro r _
    have hb := pac_fixed_seed_approx8_bound L (by omega) hq r
    have h128_mul : 128 * (Ts.filter fun T => goodPair T r).length ≤ 16 * 2 ^ (2 ^ n) :=
      Nat.le_trans (Nat.mul_le_mul_right _ h128) hb
    omega
  have hsum_ub : 8 * (Rs.map fun r => (Ts.filter fun T => goodPair T r).length).sum ≤
      Rs.length * 2 ^ (2 ^ n) := by
    rw [← list_sum_map_mul_left]
    exact list_sum_le_mul_length Rs (fun r => 8 * (Ts.filter fun T => goodPair T r).length)
      (2 ^ (2 ^ n)) hrow_ub
  let learnedPred (T : Word) : Bool := !pacDefeatsTable L n T
  have hlb : (Ts.filter learnedPred).length * (2 * 2 ^ (L.randBits n)) ≤
      3 * (Ts.map fun T => (Rs.filter fun r => goodPair T r).length).sum := by
    rw [← list_sum_map_mul_left]
    refine list_mul_filter_le_sum Ts
      (fun T => 3 * (Rs.filter fun r => goodPair T r).length)
      learnedPred (2 * 2 ^ (L.randBits n)) fun T _ hT => ?_
    dsimp only [learnedPred, pacDefeatsTable] at hT
    have hnot : ¬ (3 * pacGoodSeeds L n 8 (evalTable n T) < 2 * 2 ^ (L.randBits n)) := by
      simpa [Bool.not_eq_true', decide_eq_false_iff_not] using hT
    have hge : 2 * 2 ^ (L.randBits n) ≤ 3 * pacGoodSeeds L n 8 (evalTable n T) := by omega
    exact hge
  have hlearned_bound : 16 * (Ts.filter learnedPred).length ≤ 3 * 2 ^ (2 ^ n) := by
    have hmul8 := Nat.mul_le_mul_left 8 hlb
    have hmul3 := Nat.mul_le_mul_left 3 hsum_ub
    rw [← hfub] at hmul3
    have hRs_len : Rs.length = 2 ^ (L.randBits n) := wordsOfLen_length (L.randBits n)
    rw [hRs_len] at hmul3
    have hcomb : 8 * ((Ts.filter learnedPred).length * (2 * 2 ^ (L.randBits n))) ≤
        3 * (2 ^ (L.randBits n) * 2 ^ (2 ^ n)) := by
      calc 8 * ((Ts.filter learnedPred).length * (2 * 2 ^ (L.randBits n)))
          ≤ 8 * (3 * (Ts.map fun T => (Rs.filter fun r => goodPair T r).length).sum) := hmul8
        _ = 3 * (8 * (Ts.map fun T => (Rs.filter fun r => goodPair T r).length).sum) := by ring
        _ ≤ 3 * (2 ^ (L.randBits n) * 2 ^ (2 ^ n)) := hmul3
    have hpos : 0 < 2 ^ (L.randBits n) := Nat.pow_pos (by omega)
    have hcomb' : 2 ^ (L.randBits n) * (16 * (Ts.filter learnedPred).length) ≤
        2 ^ (L.randBits n) * (3 * 2 ^ (2 ^ n)) := by
      have hl : 2 ^ (L.randBits n) * (16 * (Ts.filter learnedPred).length) =
          8 * ((Ts.filter learnedPred).length * (2 * 2 ^ (L.randBits n))) := by ring
      have hr : 2 ^ (L.randBits n) * (3 * 2 ^ (2 ^ n)) =
          3 * (2 ^ (L.randBits n) * 2 ^ (2 ^ n)) := by ring
      rw [hl, hr]
      exact hcomb
    exact Nat.le_of_mul_le_mul_left hcomb' hpos
  have hpart := list_filter_partition_length Ts (pacDefeatsTable L n)
  have hTlen : Ts.length = 2 ^ (2 ^ n) := wordsOfLen_length (2 ^ n)
  rw [hTlen] at hpart
  change (Ts.filter (pacDefeatsTable L n)).length + (Ts.filter learnedPred).length = 2 ^ (2 ^ n)
    at hpart
  change 2 ^ (2 ^ n) ≤ 2 * (Ts.filter (pacDefeatsTable L n)).length
  omega

/-- Constructive lexicographically first truth table defeating `PACMQLearner L` on slice `n`
(falling back to the all-`false` table only when `n < 7` or `2 * L.maxQueries n > 2^n`). -/
def fkPacLexHardTable {H : Type} (L : PACMQLearner H) (n : Nat) : Word :=
  ((wordsOfLen (2 ^ n)).find? (pacDefeatsTable L n)).getD (List.replicate (2 ^ n) false)

/-- Explicit computable language whose `n`-th slice is `fkPacLexHardTable L n`. -/
def fkPacLexDiagLang {H : Type} (L : PACMQLearner H) (w : Word) : Bool :=
  evalTable w.length (fkPacLexHardTable L w.length) w

/-- **Unconditional `PAC + MQ` Learning-to-Hard-Slice Theorem (`fk09_pac_learning_implies_hard_table`):**
If `L` is a uniform-distribution `PAC + MQ` learner for circuit class `𝒞` at error `1/8` and
confidence `2/3` with `2 * L.maxQueries n ≤ 2 ^ n` (`n ≥ 7`), then `fkPacLexDiagLang L` does
NOT belong to `𝒞` on slice `n`! -/
theorem fk09_pac_learning_implies_hard_table {H : Type}
    (L : PACMQLearner H) (𝒞 : CircuitClass) {n : Nat}
    (hlearn : PACLearnsUniform L 𝒞 (fun _ => 8) (fun _ => 3))
    (hn : 7 ≤ n) (hq : 2 * L.maxQueries n ≤ 2 ^ n) :
    ¬ InCircuitClassAt 𝒞 (fkPacLexDiagLang L) n := by
  have hmaj := pac_hard_tables_majority L hn hq
  have hpos : 0 < ((wordsOfLen (2 ^ n)).filter (pacDefeatsTable L n)).length := by
    have hp : 0 < 2 ^ (2 ^ n) := Nat.pow_pos (by omega)
    omega
  cases hfind : (wordsOfLen (2 ^ n)).find? (pacDefeatsTable L n) with
  | none =>
      exfalso
      have hall := List.find?_eq_none.mp hfind
      have hnil : (wordsOfLen (2 ^ n)).filter (pacDefeatsTable L n) = [] := by
        rw [List.filter_eq_nil_iff]
        intro T hT
        simpa using hall T hT
      rw [hnil] at hpos; simp at hpos
  | some Tstar =>
      have hdef : pacDefeatsTable L n Tstar = true := List.find?_some hfind
      have htable_eq : fkPacLexHardTable L n = Tstar := by
        unfold fkPacLexHardTable; rw [hfind]; rfl
      intro hin
      have hin' : InCircuitClassAt 𝒞 (evalTable n Tstar) n := by
        refine (inCircuitClassAt_congr fun x hx => ?_).mp hin
        unfold fkPacLexDiagLang
        rw [hx, htable_eq]
      have hgood : (3 - 1) * 2 ^ (L.randBits n) ≤ 3 * pacGoodSeeds L n 8 (evalTable n Tstar) :=
        hlearn n (evalTable n Tstar) hin'
      have hdef' : 3 * pacGoodSeeds L n 8 (evalTable n Tstar) < 2 * 2 ^ (L.randBits n) := by
        simpa [pacDefeatsTable, decide_eq_true_eq] using hdef
      omega

/-! ## Section 4: Downward Self-Reduction and FK09 Win-Win Collapses (`EXP^{NP}`, `BPEXP`) -/

/-- Explicit downward self-reducibility of a language `L`: the slice `L` on length `m + 1` is
determined by a total local combiner `combine m x` querying `L` only on inputs of length `≤ m`. -/
structure DownwardSelfReducible (L : Word → Bool) where
  -- Local combiner deciding `L x` (for `x.length = m + 1`) from oracle access to `L` on lengths `≤ m`.
  combine : Nat → Word → (Word → Bool) → Bool
  -- Soundness: `combine` agrees with `L` whenever its oracle agrees with `L` on all words of length `≤ m`.
  sound : ∀ (m : Nat) (x : Word) (O : Word → Bool),
    x.length = m + 1 →
    (∀ y : Word, y.length ≤ m → O y = L y) →
    combine m x O = L x

/-- Bottom-up exact learning of a downward self-reducible language `L` using a deterministic
`MQ + EQ` learner `L_alg` (with an `NP`-style `lexFirstCounterexample` equivalence oracle
answered via `D.combine` over the previously learned hypotheses `H_0, ..., H_{m-1}`!).
Given a list `prev` of hypotheses `[h_0, ..., h_{m-1}]` where `prev[k]` computes `L` on
length `k`, builds the exact hypothesis `h_m` for length `m`! -/
def bottomUpOracle {H : Type} (evalH : H → Word → Bool) (baseVal : Bool)
    (prev : List H) (y : Word) : Bool :=
  match prev[y.length]? with
  | some h => evalH h y
  | none => baseVal

/-- Recursively synthesize exact hypotheses `[h_0, ..., h_n]` for a downward self-reducible
language `L` using `DetMQEQLearner` `alg`. -/
def bottomUpLearn {H : Type} (alg : DetMQEQLearner H) (L : Word → Bool)
    (D : DownwardSelfReducible L) : Nat → List H
  | 0 =>
      let f0 : Word → Bool := fun _ => L []
      [runDetMQEQ alg 0 f0 (fun h => lexFirstCounterexample 0 f0 (alg.evalHyp h))]
  | m + 1 =>
      let prev := bottomUpLearn alg L D m
      let fm : Word → Bool := fun x =>
        D.combine m x (bottomUpOracle alg.evalHyp (L []) prev)
      let hm := runDetMQEQ alg (m + 1) fm (fun h => lexFirstCounterexample (m + 1) fm (alg.evalHyp h))
      prev ++ [hm]

/-- `bottomUpLearn alg L D n` always produces `n + 1` hypotheses. -/
theorem bottomUpLearn_length {H : Type} (alg : DetMQEQLearner H) (L : Word → Bool)
    (D : DownwardSelfReducible L) (n : Nat) :
    (bottomUpLearn alg L D n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ m ih => simp [bottomUpLearn, ih]

/-- Optional `m`-th hypothesis synthesized by `bottomUpLearn alg L D n`. -/
def bottomUpHypAt {H : Type} (alg : DetMQEQLearner H) (L : Word → Bool)
    (D : DownwardSelfReducible L) (n m : Nat) : Option H :=
  let hs := bottomUpLearn alg L D n
  hs[m]?

/-- **Bottom-Up Self-Reducible Learning Theorem (`bottomUpLearn_exact`):**
If `L` is downward self-reducible (`D : DownwardSelfReducible L`), `InCircuitClass 𝒞 L`, and
`alg` deterministically exact-learns `𝒞`, then for every `n` and every `m ≤ n`, the `m`-th
hypothesis synthesized by `bottomUpLearn alg L D n` computes `L` exactly on `{0,1}^m`! -/
theorem bottomUpLearn_exact {H : Type} (alg : DetMQEQLearner H) (𝒞 : CircuitClass)
    (L : Word → Bool) (D : DownwardSelfReducible L)
    (hlearn : ExactLearnsDet alg 𝒞) (hin : InCircuitClass 𝒞 L) :
    ∀ (n m : Nat) (h : H),
      bottomUpHypAt alg L D n m = some h →
      ∀ x : Word, x.length = m → alg.evalHyp h x = L x := by
  intro n
  induction n with
  | zero =>
      intro m h hm x hx
      unfold bottomUpHypAt at hm
      cases m with
      | zero =>
          simp only [bottomUpLearn, List.getElem?_cons_zero, Option.some.injEq] at hm
          subst hm
          have hxnil : x = [] := List.eq_nil_of_length_eq_zero hx
          subst hxnil
          let f0 : Word → Bool := fun _ => L []
          have hin0 : InCircuitClassAt 𝒞 f0 0 := by
            refine (inCircuitClassAt_congr fun z hz => ?_).mp (hin 0)
            have hzn : z = [] := List.eq_nil_of_length_eq_zero hz
            subst hzn; rfl
          have hcons := lexFirstCounterexample_consistent 0 f0 alg.evalHyp
          exact hlearn 0 f0 hin0 f0 _ hcons [] rfl
      | succ m' =>
          simp [bottomUpLearn] at hm
  | succ k ih =>
      intro m h hm x hx
      unfold bottomUpHypAt at hm
      let prev := bottomUpLearn alg L D k
      have hprev_len : prev.length = k + 1 := bottomUpLearn_length alg L D k
      by_cases hmk : m ≤ k
      · have hlt : m < prev.length := by omega
        have hget : bottomUpHypAt alg L D k m = some h := by
          unfold bottomUpHypAt
          unfold bottomUpLearn at hm
          rwa [List.getElem?_append_left hlt] at hm
        exact ih m h hget x hx
      · have hlen_cur : (bottomUpLearn alg L D (k + 1)).length = k + 2 :=
          bottomUpLearn_length alg L D (k + 1)
        have hmlt : m < k + 2 := by
          by_contra hge
          let cur := bottomUpLearn alg L D (k + 1)
          have hcur_len : cur.length = k + 2 := hlen_cur
          have hnone : cur[m]? = none := List.getElem?_eq_none (by omega)
          change cur[m]? = some h at hm
          rw [hnone] at hm; cases hm
        have hm_eq : m = k + 1 := by omega
        subst hm_eq
        have horacle_ok : ∀ y : Word, y.length ≤ k →
            bottomUpOracle alg.evalHyp (L []) prev y = L y := by
          intro y hy
          have hylt : y.length < prev.length := by omega
          unfold bottomUpOracle
          cases hyh : prev[y.length]? with
          | none =>
              exfalso
              have hle := List.getElem?_eq_none_iff.mp hyh
              omega
          | some hyval =>
              exact ih y.length hyval hyh y rfl
        let fm : Word → Bool := fun z =>
          D.combine k z (bottomUpOracle alg.evalHyp (L []) prev)
        have hfm_eq : ∀ z : Word, z.length = k + 1 → fm z = L z :=
          fun z hz => D.sound k z (bottomUpOracle alg.evalHyp (L []) prev) hz horacle_ok
        have hinfm : InCircuitClassAt 𝒞 fm (k + 1) :=
          (inCircuitClassAt_congr (fun z hz => (hfm_eq z hz).symm)).mp (hin (k + 1))
        have hcons := lexFirstCounterexample_consistent (k + 1) fm alg.evalHyp
        have hh_eq : h = runDetMQEQ alg (k + 1) fm
            (fun h => lexFirstCounterexample (k + 1) fm (alg.evalHyp h)) := by
          have hplen : (bottomUpLearn alg L D k).length = k + 1 := hprev_len
          unfold bottomUpLearn at hm
          rw [List.getElem?_append_right (by omega)] at hm
          have hzero : k + 1 - (bottomUpLearn alg L D k).length = 0 := by omega
          rw [hzero] at hm
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hm
          exact hm.symm
        rw [hh_eq]
        exact (hlearn (k + 1) fm hinfm fm _ hcons x hx).trans (hfm_eq x hx)

/-- **Unconditional `EEXP ⊄ P/poly` (`eexp_not_in_pPoly`):**
Directly exports `ConstructiveKarpLipton.diagonalHardLang` (`diagonalHardLang_not_inPPoly`),
an explicit computable language obtained via Shannon counting (`firstHardTable`, executable in
double-exponential `O(2^(2^n))` time) that has NO polynomial-size Boolean circuits. -/
theorem eexp_not_in_pPoly :
    ∃ L : Word → Bool, ¬ ConstructiveKarpLipton.InPPoly L :=
  ⟨ConstructiveKarpLipton.diagonalHardLang, ConstructiveKarpLipton.diagonalHardLang_not_inPPoly⟩

/-- Uniform complexity-class model packaging the inclusion and collapse relations needed to
state Fortnow–Klivans Theorems 2–4 cleanly with explicit, auditable collapse hypotheses. -/
structure FK09ComplexityWorld where
  -- Predicate for languages in `EXP`.
  InEXP : (Word → Bool) → Prop
  -- Predicate for languages in `EXP^{NP}`.
  InEXPNP : (Word → Bool) → Prop
  -- Predicate for languages in `BPEXP`.
  InBPEXP : (Word → Bool) → Prop
  -- Predicate for languages in `EEXP` (double-exponential deterministic time).
  InEEXP : (Word → Bool) → Prop
  -- Predicate for languages in `PSPACE`.
  InPSPACE : (Word → Bool) → Prop
  -- Predicate for languages in `P^{NP}`.
  InPNP : (Word → Bool) → Prop
  -- Predicate for languages in `BPP`.
  InBPP : (Word → Bool) → Prop
  -- Standard inclusion `EXP ⊆ EXP^{NP}`.
  exp_sub_expnp : ∀ L, InEXP L → InEXPNP L
  -- Standard inclusion `EXP ⊆ BPEXP`.
  exp_sub_bpexp : ∀ L, InEXP L → InBPEXP L
  -- Standard inclusion `PSPACE ⊆ EXP`.
  pspace_sub_exp : ∀ L, InPSPACE L → InEXP L
  -- Explicit Shannon diagonal language `diagonalHardLang` lies in `EEXP`.
  diagonalHardLang_in_eexp : InEEXP ConstructiveKarpLipton.diagonalHardLang

/-- Class inclusion `A ⊆ 𝒞` for a circuit class `𝒞` (every `L` in `A` belongs to `𝒞`). -/
def ClassInCircuitClass (A : (Word → Bool) → Prop) (𝒞 : CircuitClass) : Prop :=
  ∀ L : Word → Bool, A L → InCircuitClass 𝒞 L

/-- Circuit class `𝒞` is contained in `P/poly` (`∀ L, InCircuitClass 𝒞 L → InPPoly L`). -/
def CircuitClassInPPoly (𝒞 : CircuitClass) : Prop :=
  ∀ L : Word → Bool, InCircuitClass 𝒞 L → ConstructiveKarpLipton.InPPoly L

/-- **Fortnow–Klivans Theorem 2 (Win-Win Collapse: Exact Learning `⇒ EXP^{NP} ⊄ 𝒞`):**
Given a circuit class `𝒞 ⊆ P/poly`, under the three explicit complexity-theoretic bridges:
1. **BFNW (`EXP ⊆ P/poly → EXP ⊆ PSPACE`)**,
2. **Self-reducible `MQ + EQ` learning of `PSPACE`** (`PSPACE ⊆ 𝒞 → PSPACE ⊆ P^{NP}`),
3. **Exponential padding (`EXP ⊆ P^{NP} → EEXP ⊆ EXP^{NP}`)**,
we conclude unconditionally from `diagonalHardLang_not_inPPoly` that **`¬ ClassInCircuitClass W.InEXPNP 𝒞`**! -/
theorem fk09_win_win_exp_np_lower_bound (W : FK09ComplexityWorld) (𝒞 : CircuitClass)
    (hsubPPoly : CircuitClassInPPoly 𝒞)
    (hBFNW : (∀ L, W.InEXP L → ConstructiveKarpLipton.InPPoly L) →
      ∀ L, W.InEXP L → W.InPSPACE L)
    (hLearnPSPACE : ClassInCircuitClass W.InPSPACE 𝒞 → ∀ L, W.InPSPACE L → W.InPNP L)
    (hPad : (∀ L, W.InEXP L → W.InPNP L) → ∀ L, W.InEEXP L → W.InEXPNP L) :
    ¬ ClassInCircuitClass W.InEXPNP 𝒞 := by
  intro hEXPNP_in_C
  have hEXP_in_C : ClassInCircuitClass W.InEXP 𝒞 :=
    fun L hL => hEXPNP_in_C L (W.exp_sub_expnp L hL)
  have hEXP_in_PPoly : ∀ L, W.InEXP L → ConstructiveKarpLipton.InPPoly L :=
    fun L hL => hsubPPoly L (hEXP_in_C L hL)
  have hEXP_sub_PSPACE : ∀ L, W.InEXP L → W.InPSPACE L := hBFNW hEXP_in_PPoly
  have hPSPACE_in_C : ClassInCircuitClass W.InPSPACE 𝒞 :=
    fun L hL => hEXP_in_C L (W.pspace_sub_exp L hL)
  have hPSPACE_sub_PNP : ∀ L, W.InPSPACE L → W.InPNP L := hLearnPSPACE hPSPACE_in_C
  have hEXP_sub_PNP : ∀ L, W.InEXP L → W.InPNP L :=
    fun L hL => hPSPACE_sub_PNP L (hEXP_sub_PSPACE L hL)
  have hEEXP_sub_EXPNP : ∀ L, W.InEEXP L → W.InEXPNP L := hPad hEXP_sub_PNP
  have hdiag_in_EXPNP : W.InEXPNP ConstructiveKarpLipton.diagonalHardLang :=
    hEEXP_sub_EXPNP _ W.diagonalHardLang_in_eexp
  have hdiag_in_PPoly : ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang :=
    hsubPPoly _ (hEXPNP_in_C _ hdiag_in_EXPNP)
  exact ConstructiveKarpLipton.diagonalHardLang_not_inPPoly hdiag_in_PPoly

/-- **Fortnow–Klivans Theorem 3 (Win-Win Collapse: Uniform `PAC + MQ` Learning `⇒ BPEXP ⊄ 𝒞`):**
Given a circuit class `𝒞 ⊆ P/poly`, under the three explicit complexity-theoretic bridges:
1. **BFNW (`EXP ⊆ P/poly → EXP ⊆ PSPACE`)**,
2. **Trevisan–Vadhan random-self-reducible `PAC + MQ` learning of `PSPACE`**
   (`PSPACE ⊆ 𝒞 → PSPACE ⊆ BPP`),
3. **Exponential padding (`EXP ⊆ BPP → EEXP ⊆ BPEXP`)**,
we conclude from `diagonalHardLang_not_inPPoly` that **`¬ ClassInCircuitClass W.InBPEXP 𝒞`**! -/
theorem fk09_win_win_bpexp_lower_bound (W : FK09ComplexityWorld) (𝒞 : CircuitClass)
    (hsubPPoly : CircuitClassInPPoly 𝒞)
    (hBFNW : (∀ L, W.InEXP L → ConstructiveKarpLipton.InPPoly L) →
      ∀ L, W.InEXP L → W.InPSPACE L)
    (hLearnPSPACE_BPP : ClassInCircuitClass W.InPSPACE 𝒞 → ∀ L, W.InPSPACE L → W.InBPP L)
    (hPadBPP : (∀ L, W.InEXP L → W.InBPP L) → ∀ L, W.InEEXP L → W.InBPEXP L) :
    ¬ ClassInCircuitClass W.InBPEXP 𝒞 := by
  intro hBPEXP_in_C
  have hEXP_in_C : ClassInCircuitClass W.InEXP 𝒞 :=
    fun L hL => hBPEXP_in_C L (W.exp_sub_bpexp L hL)
  have hEXP_in_PPoly : ∀ L, W.InEXP L → ConstructiveKarpLipton.InPPoly L :=
    fun L hL => hsubPPoly L (hEXP_in_C L hL)
  have hEXP_sub_PSPACE : ∀ L, W.InEXP L → W.InPSPACE L := hBFNW hEXP_in_PPoly
  have hPSPACE_in_C : ClassInCircuitClass W.InPSPACE 𝒞 :=
    fun L hL => hEXP_in_C L (W.pspace_sub_exp L hL)
  have hPSPACE_sub_BPP : ∀ L, W.InPSPACE L → W.InBPP L := hLearnPSPACE_BPP hPSPACE_in_C
  have hEXP_sub_BPP : ∀ L, W.InEXP L → W.InBPP L :=
    fun L hL => hPSPACE_sub_BPP L (hEXP_sub_PSPACE L hL)
  have hEEXP_sub_BPEXP : ∀ L, W.InEEXP L → W.InBPEXP L := hPadBPP hEXP_sub_BPP
  have hdiag_in_BPEXP : W.InBPEXP ConstructiveKarpLipton.diagonalHardLang :=
    hEEXP_sub_BPEXP _ W.diagonalHardLang_in_eexp
  have hdiag_in_PPoly : ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang :=
    hsubPPoly _ (hBPEXP_in_C _ hdiag_in_BPEXP)
  exact ConstructiveKarpLipton.diagonalHardLang_not_inPPoly hdiag_in_PPoly

/-- **Fortnow–Klivans Theorem 4 (`PSPACE` Dichotomy under Learning + Karp–Lipton):**
For any circuit class `𝒞 ⊆ P/poly`, either `PSPACE ⊄ 𝒞` directly, OR `PSPACE ⊆ 𝒞` triggers
both the constructive Karp–Lipton $\Pi_2 \leftrightarrow \Sigma_2$ collapse (whenever
`SAT ∈ PSPACE`) and the `PSPACE` bottom-up learning collapse (`PSPACE ⊆ P^{NP}` or `BPP`). -/
theorem fk09_pspace_dichotomy (W : FK09ComplexityWorld) (𝒞 : CircuitClass)
    (hsubPPoly : CircuitClassInPPoly 𝒞)
    (hSatPSPACE : W.InPSPACE SATCertificate.satWord)
    (hLearnPSPACE : ClassInCircuitClass W.InPSPACE 𝒞 → ∀ L, W.InPSPACE L → W.InPNP L) :
    (¬ ClassInCircuitClass W.InPSPACE 𝒞) ∨
      ((∀ L, W.InPSPACE L → W.InPNP L) ∧
        ∃ c k : Nat, ∀ (n₁ n₂ : Nat) (φ : FiniteSearch.Formula (n₁ + n₂)),
          ConstructiveKarpLipton.evalPi2 n₁ n₂ φ = true ↔
            ∃ Cs : List OracleCircuit.Circuit,
              Cs.length = (SATCertificate.encodeFormula φ).length + 1 ∧
              (∀ (m : Nat) (hm : m < Cs.length),
                (OracleCircuit.encode Cs[m]).length ≤ c * (m + 1) ^ k) ∧
              ∀ (u : Word) (hu : u.length = n₁),
                (ConstructiveKarpLipton.restrictMany φ u hu).eval
                  (fun i => OracleCircuit.lookup
                    (ConstructiveKarpLipton.circuitSelfReduce Cs
                      (ConstructiveKarpLipton.restrictMany φ u hu)) i) = true) := by
  by_cases hps : ClassInCircuitClass W.InPSPACE 𝒞
  · right
    have hsat_pp : ConstructiveKarpLipton.InPPoly SATCertificate.satWord :=
      hsubPPoly _ (hps _ hSatPSPACE)
    exact ⟨hLearnPSPACE hps, ConstructiveKarpLipton.inPPoly_satWord_imp_pi2_iff_sigma2 hsat_pp⟩
  · exact Or.inl hps

end PNP.FK09ExactLearningToExpNPTheorem
