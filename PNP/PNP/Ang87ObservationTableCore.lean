/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Ang87DFAMyhillNerodeCore

/-!
# Angluin Observation Tables, Hypothesis Automata & Strict Progress (`PNP.Ang87ObservationTableCore`)

This module formalizes Dana Angluin's observation-table calculus (*Learning regular sets
from queries and counterexamples*, *Inf. Comput.* 75(2):87–106, 1987,
`doi:10.1016/0890-5401(87)90052-6`):

1. **Observation Tables `(S, E, T)` (`ObsTable`, `PrefixClosed`, `SuffixClosed`, `ValidTable`):**
   Prefix-closed access strings `S : List (List α)`, suffix-closed experiments
   `E : List (List α)`, membership predicate `T : List α → Bool`, list-based row signatures
   `rowSig T E s` and subtype-indexed `rowFn T E s`, plus computable closure/consistency
   deciders (`findUnclosed`, `findInconsistent`, `IsClosed`, `IsConsistent`).
2. **Canonical Hypothesis Automaton `tableToDFA` & Table Soundness:**
   Constructs the computable DFA `tableToDFA tbl hpos : AngDFA α (Fin (distinctRows tbl))`
   for any observation table with `0 < distinctRows tbl`, proves exact agreement on all
   upper- and lower-table entries `s ++ e` and `s ++ [a] ++ e`
   (`tableToDFA_agrees_on_table`), and proves `tableToDFA` is minimal for its own language
   (`tableToDFA_minimal_for_self`).
3. **Strict-Progress Monotonicity & Upper Ceiling:**
   - `closeStep_increases_distinctRows`: closing an unclosed pair `(s, a)` increases
     `distinctRows` by `1`.
   - `consistentStep_increases_distinctRows`: resolving an inconsistency `(s₁, s₂, a, e)`
     by adding `a :: e` to `E` strictly increases `distinctRows` by `≥ 1`.
   - `counterexample_increases_distinctRows`: adding all prefixes of any counterexample `γ`
     disagreeing with `tableToDFA` guarantees that any closed, consistent extension strictly
     increases `distinctRows` by `≥ 1`.
   - `distinctRows_le_nerodeIndex`: at every point while `T` agrees with a regular language `L`,
     `distinctRows ≤ nerodeIndex L` (and `≤ Fintype.card Q` for any DFA accepting `L`).
-/

set_option autoImplicit false

namespace PNP.Ang87ObservationTableCore

open PNP.Ang87DFAMyhillNerodeCore

/-! ## Section 1: Observation Tables, Row Signatures, Closedness & Consistency -/

/-- Angluin's observation table `(S, E, T)` over alphabet `α`: `S` holds access prefixes,
`E` holds distinguishing experiment suffixes, and `T` gives membership outcomes. -/
structure ObsTable (α : Type) where
  -- Prefix-closed list of access prefixes (upper rows).
  S : List (List α)
  -- Suffix-closed list of distinguishing experiments (columns).
  E : List (List α)
  -- Membership valuation for words `s ++ e` and `s ++ [a] ++ e`.
  T : List α → Bool

/-- Prefix closure predicate on a list of strings `S`. -/
def PrefixClosed {α : Type} (S : List (List α)) : Prop :=
  ∀ s ∈ S, ∀ p : List α, p <+: s → p ∈ S

/-- Suffix closure predicate on a list of strings `E`. -/
def SuffixClosed {α : Type} (E : List (List α)) : Prop :=
  ∀ e ∈ E, ∀ q : List α, q <:+ e → q ∈ E

/-- Structural validity of an observation table: `[] ∈ S`, `[] ∈ E`, `S` is prefix-closed,
and `E` is suffix-closed. -/
def ValidTable {α : Type} (tbl : ObsTable α) : Prop :=
  [] ∈ tbl.S ∧ [] ∈ tbl.E ∧ PrefixClosed tbl.S ∧ SuffixClosed tbl.E

/-- Row signature `rowSig tbl s` as the list of Boolean evaluations `tbl.T (s ++ e)` over
`e ∈ tbl.E`. -/
def rowSig {α : Type} (tbl : ObsTable α) (s : List α) : List Bool :=
  tbl.E.map (fun e => tbl.T (s ++ e))

/-- Functional row signature `rowFn tbl s : { e // e ∈ tbl.E } → Bool`. -/
def rowFn {α : Type} (tbl : ObsTable α) (s : List α) (e : { x : List α // x ∈ tbl.E }) : Bool :=
  tbl.T (s ++ e.1)

/-- Two strings have equal `rowSig` iff they agree on `tbl.T (s ++ e)` for every `e ∈ tbl.E`. -/
theorem rowSig_eq_iff {α : Type} (tbl : ObsTable α) (s₁ s₂ : List α) :
    rowSig tbl s₁ = rowSig tbl s₂ ↔ ∀ e ∈ tbl.E, tbl.T (s₁ ++ e) = tbl.T (s₂ ++ e) := by
  unfold rowSig
  constructor
  · intro h e he
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    have hget := congrArg (fun l => l[i]?) h
    simpa [List.getElem?_eq_getElem hi] using hget
  · intro h
    exact List.map_congr_left h

/-- `rowSig` equality coincides with pointwise equality of `rowFn`. -/
theorem rowSig_eq_iff_rowFn {α : Type} (tbl : ObsTable α) (s₁ s₂ : List α) :
    rowSig tbl s₁ = rowSig tbl s₂ ↔ rowFn tbl s₁ = rowFn tbl s₂ := by
  rw [rowSig_eq_iff]
  constructor
  · intro h; funext e; exact h e.1 e.2
  · intro h e he; exact congrFun h ⟨e, he⟩

/-- Closedness of an observation table with respect to alphabet list `alpha`:
every lower row `s ++ [a]` (`s ∈ S`, `a ∈ alpha`) matches some upper row `s' ∈ S`. -/
def IsClosed {α : Type} (alpha : List α) (tbl : ObsTable α) : Prop :=
  ∀ s ∈ tbl.S, ∀ a ∈ alpha, ∃ s' ∈ tbl.S, rowSig tbl (s ++ [a]) = rowSig tbl s'

/-- Consistency of an observation table with respect to alphabet list `alpha`:
equal upper rows `s₁, s₂ ∈ S` remain equal after any single-symbol extension `++ [a]`. -/
def IsConsistent {α : Type} (alpha : List α) (tbl : ObsTable α) : Prop :=
  ∀ s₁ ∈ tbl.S, ∀ s₂ ∈ tbl.S,
    rowSig tbl s₁ = rowSig tbl s₂ → ∀ a ∈ alpha, rowSig tbl (s₁ ++ [a]) = rowSig tbl (s₂ ++ [a])

/-- Deduplicated list of distinct upper-row signatures in `tbl.S`. -/
def distinctRowList {α : Type} (tbl : ObsTable α) : List (List Bool) :=
  (tbl.S.map (rowSig tbl)).dedup

/-- Number of distinct row signatures occurring in `tbl.S`. -/
def distinctRows {α : Type} (tbl : ObsTable α) : Nat :=
  (distinctRowList tbl).length

/-- `distinctRowList tbl` is duplicate-free. -/
theorem distinctRowList_nodup {α : Type} (tbl : ObsTable α) :
    (distinctRowList tbl).Nodup :=
  List.nodup_dedup _

/-- Membership in `distinctRowList tbl` characterizes row signatures realized in `tbl.S`. -/
theorem mem_distinctRowList_iff {α : Type} (tbl : ObsTable α) (r : List Bool) :
    r ∈ distinctRowList tbl ↔ ∃ s ∈ tbl.S, rowSig tbl s = r := by
  simp only [distinctRowList, List.mem_dedup, List.mem_map]

/-- Any non-empty `tbl.S` guarantees `0 < distinctRows tbl`. -/
theorem distinctRows_pos_of_mem {α : Type} {tbl : ObsTable α} {s : List α} (hs : s ∈ tbl.S) :
    0 < distinctRows tbl := by
  have hmem : rowSig tbl s ∈ distinctRowList tbl :=
    (mem_distinctRowList_iff tbl _).mpr ⟨s, hs, rfl⟩
  exact List.length_pos_of_mem hmem

/-- Computable witness finder for non-closedness: returns `some (s, a)` whenever
`rowSig tbl (s ++ [a])` matches no row in `tbl.S`, and `none` iff `IsClosed alpha tbl`. -/
def findUnclosed {α : Type} (alpha : List α) (tbl : ObsTable α) : Option (List α × α) :=
  let rows := tbl.S.map (rowSig tbl)
  tbl.S.findSome? fun s =>
    alpha.findSome? fun a =>
      if rows.contains (rowSig tbl (s ++ [a])) then none else some (s, a)

private theorem findSome?_eq_none_iff {β γ : Type} (l : List β) (f : β → Option γ) :
    l.findSome? f = none ↔ ∀ x ∈ l, f x = none := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.findSome?_cons, List.mem_cons, forall_eq_or_imp]
      cases hfx : f x with
      | none => simp [ih]
      | some v => simp

private theorem findSome?_eq_some_spec {β γ : Type} (l : List β) (f : β → Option γ) {y : γ}
    (h : l.findSome? f = some y) : ∃ x ∈ l, f x = some y := by
  induction l with
  | nil => simp at h
  | cons x xs ih =>
      simp only [List.findSome?_cons] at h
      cases hfx : f x with
      | none =>
          rw [hfx] at h
          obtain ⟨z, hz_mem, hz_eq⟩ := ih h
          exact ⟨z, List.mem_cons_of_mem x hz_mem, hz_eq⟩
      | some v =>
          rw [hfx] at h
          cases h
          exact ⟨x, List.mem_cons_self, hfx⟩

/-- Soundness of `findUnclosed`: returning `some (s, a)` yields a genuine unclosed witness. -/
theorem findUnclosed_some_spec {α : Type} (alpha : List α) (tbl : ObsTable α)
    {s : List α} {a : α} (h : findUnclosed alpha tbl = some (s, a)) :
    s ∈ tbl.S ∧ a ∈ alpha ∧ ∀ s' ∈ tbl.S, rowSig tbl (s ++ [a]) ≠ rowSig tbl s' := by
  unfold findUnclosed at h
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ := findSome?_eq_some_spec tbl.S _ h
  obtain ⟨a₀, ha₀_mem, ha₀_eq⟩ := findSome?_eq_some_spec alpha _ hs₀_eq
  split_ifs at ha₀_eq with hc
  cases ha₀_eq
  refine ⟨hs₀_mem, ha₀_mem, fun s' hs' heq => ?_⟩
  have hmem_rows : rowSig tbl (s ++ [a]) ∈ tbl.S.map (rowSig tbl) :=
    List.mem_map.mpr ⟨s', hs', heq.symm⟩
  have hct : (tbl.S.map (rowSig tbl)).contains (rowSig tbl (s ++ [a])) = true :=
    List.contains_iff_mem.mpr hmem_rows
  exact hc hct

/-- Completeness of `findUnclosed`: `findUnclosed alpha tbl = none` iff `IsClosed alpha tbl`. -/
theorem findUnclosed_none_iff {α : Type} (alpha : List α) (tbl : ObsTable α) :
    findUnclosed alpha tbl = none ↔ IsClosed alpha tbl := by
  unfold findUnclosed IsClosed
  rw [findSome?_eq_none_iff]
  constructor
  · intro h s hs a ha
    have ha_none := (findSome?_eq_none_iff alpha _).mp (h s hs) a ha
    split_ifs at ha_none with hc
    have hmem : rowSig tbl (s ++ [a]) ∈ tbl.S.map (rowSig tbl) :=
      List.contains_iff_mem.mp hc
    obtain ⟨s', hs', heq⟩ := List.mem_map.mp hmem
    exact ⟨s', hs', heq.symm⟩
  · intro h s hs
    rw [findSome?_eq_none_iff]
    intro a ha
    obtain ⟨s', hs', heq⟩ := h s hs a ha
    have hmem : rowSig tbl (s ++ [a]) ∈ tbl.S.map (rowSig tbl) :=
      List.mem_map.mpr ⟨s', hs', heq.symm⟩
    have hct : (tbl.S.map (rowSig tbl)).contains (rowSig tbl (s ++ [a])) = true :=
      List.contains_iff_mem.mpr hmem
    simp only [hct, ↓reduceIte]

/-- Computable witness finder for non-consistency: returns `some (s₁, s₂, a, e)` when
`rowSig tbl s₁ = rowSig tbl s₂` yet `tbl.T (s₁ ++ [a] ++ e) ≠ tbl.T (s₂ ++ [a] ++ e)`. -/
def findInconsistent {α : Type} (alpha : List α) (tbl : ObsTable α) :
    Option (List α × List α × α × List α) :=
  tbl.S.findSome? fun s₁ =>
    tbl.S.findSome? fun s₂ =>
      if rowSig tbl s₁ == rowSig tbl s₂ then
        alpha.findSome? fun a =>
          tbl.E.findSome? fun e =>
            if tbl.T (s₁ ++ [a] ++ e) != tbl.T (s₂ ++ [a] ++ e) then
              some (s₁, s₂, a, e)
            else none
      else none

/-- Soundness of `findInconsistent`: returning `some (s₁, s₂, a, e)` yields a witness
violating `IsConsistent`. -/
theorem findInconsistent_some_spec {α : Type} (alpha : List α) (tbl : ObsTable α)
    {s₁ s₂ : List α} {a : α} {e : List α}
    (h : findInconsistent alpha tbl = some (s₁, s₂, a, e)) :
    s₁ ∈ tbl.S ∧ s₂ ∈ tbl.S ∧ a ∈ alpha ∧ e ∈ tbl.E ∧
      rowSig tbl s₁ = rowSig tbl s₂ ∧ tbl.T (s₁ ++ [a] ++ e) ≠ tbl.T (s₂ ++ [a] ++ e) := by
  unfold findInconsistent at h
  obtain ⟨x₁, hx₁, hx₁_eq⟩ := findSome?_eq_some_spec tbl.S _ h
  obtain ⟨x₂, hx₂, hx₂_eq⟩ := findSome?_eq_some_spec tbl.S _ hx₁_eq
  split_ifs at hx₂_eq with hrow
  obtain ⟨a₀, ha₀, ha₀_eq⟩ := findSome?_eq_some_spec alpha _ hx₂_eq
  obtain ⟨e₀, he₀, he₀_eq⟩ := findSome?_eq_some_spec tbl.E _ ha₀_eq
  split_ifs at he₀_eq with hdiff
  cases he₀_eq
  exact ⟨hx₁, hx₂, ha₀, he₀, eq_of_beq hrow, bne_iff_ne.mp hdiff⟩

/-- Completeness of `findInconsistent`: `findInconsistent alpha tbl = none` iff
`IsConsistent alpha tbl`. -/
theorem findInconsistent_none_iff {α : Type} (alpha : List α) (tbl : ObsTable α) :
    findInconsistent alpha tbl = none ↔ IsConsistent alpha tbl := by
  unfold findInconsistent IsConsistent
  rw [findSome?_eq_none_iff]
  constructor
  · intro h s₁ hs₁ s₂ hs₂ hrow a ha
    have hs₂_none := (findSome?_eq_none_iff tbl.S _).mp (h s₁ hs₁) s₂ hs₂
    have hbeq : (rowSig tbl s₁ == rowSig tbl s₂) = true := beq_iff_eq.mpr hrow
    simp only [hbeq, ↓reduceIte] at hs₂_none
    have ha_none := (findSome?_eq_none_iff alpha _).mp hs₂_none a ha
    have he_none := (findSome?_eq_none_iff tbl.E _).mp ha_none
    rw [rowSig_eq_iff]
    intro e he
    have hne := he_none e he
    split_ifs at hne with hdiff
    by_contra hne_eq
    exact hdiff (bne_iff_ne.mpr (by simpa only [List.append_assoc] using hne_eq))
  · intro h s₁ hs₁
    rw [findSome?_eq_none_iff]
    intro s₂ hs₂
    split_ifs with hbeq
    · rw [findSome?_eq_none_iff]
      intro a ha
      rw [findSome?_eq_none_iff]
      intro e he
      have hrow := (rowSig_eq_iff tbl (s₁ ++ [a]) (s₂ ++ [a])).mp
        (h s₁ hs₁ s₂ hs₂ (eq_of_beq hbeq) a ha) e he
      simp only [hrow, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    · rfl

/-! ## Section 2: Canonical Hypothesis Automaton `tableToDFA` & Table Soundness -/

/-- Index of row signature `r` in `distinctRowList tbl`, defaulting to state `0` if absent. -/
def rowIndex {α : Type} (tbl : ObsTable α) (hpos : 0 < distinctRows tbl)
    (r : List Bool) : Fin (distinctRows tbl) :=
  let idx := (distinctRowList tbl).idxOf r
  if hlt : idx < distinctRows tbl then ⟨idx, hlt⟩ else ⟨0, hpos⟩

/-- Representative prefix `s ∈ tbl.S` realizing row signature `r` (defaulting to `[]`). -/
def rowRep {α : Type} (tbl : ObsTable α) (r : List Bool) : List α :=
  (tbl.S.find? (fun s => rowSig tbl s == r)).getD []

/-- Whenever `r ∈ distinctRowList tbl`, indexing by `rowIndex` recovers `r` identically. -/
theorem getElem_rowIndex {α : Type} (tbl : ObsTable α) (hpos : 0 < distinctRows tbl)
    {r : List Bool} (hr : r ∈ distinctRowList tbl) :
    (distinctRowList tbl)[(rowIndex tbl hpos r).val]'(rowIndex tbl hpos r).isLt = r := by
  unfold rowIndex
  have hlt : (distinctRowList tbl).idxOf r < distinctRows tbl :=
    List.idxOf_lt_length_of_mem hr
  simp only [hlt, ↓reduceDIte]
  exact List.getElem_idxOf hlt

/-- `rowIndex` is injective on row signatures present in `distinctRowList tbl`. -/
theorem rowIndex_eq_iff {α : Type} (tbl : ObsTable α) (hpos : 0 < distinctRows tbl)
    {r₁ r₂ : List Bool} (hr₁ : r₁ ∈ distinctRowList tbl) (hr₂ : r₂ ∈ distinctRowList tbl) :
    rowIndex tbl hpos r₁ = rowIndex tbl hpos r₂ ↔ r₁ = r₂ := by
  constructor
  · intro h
    have hval := congrArg Fin.val h
    have h1 := getElem_rowIndex tbl hpos hr₁
    have h2 := getElem_rowIndex tbl hpos hr₂
    rw [← h1, ← h2]
    congr 1
  · intro h; subst h; rfl

/-- Whenever `r ∈ distinctRowList tbl`, `rowRep tbl r` belongs to `tbl.S` and has
signature `r`. -/
theorem rowRep_spec {α : Type} (tbl : ObsTable α) {r : List Bool}
    (hr : r ∈ distinctRowList tbl) :
    rowRep tbl r ∈ tbl.S ∧ rowSig tbl (rowRep tbl r) = r := by
  obtain ⟨s, hs_mem, hs_eq⟩ := (mem_distinctRowList_iff tbl r).mp hr
  have hne : tbl.S.find? (fun x => rowSig tbl x == r) ≠ none := by
    intro hnone
    have hall := List.find?_eq_none.mp hnone s hs_mem
    exact hall (beq_iff_eq.mpr hs_eq)
  cases hf : tbl.S.find? (fun x => rowSig tbl x == r) with
  | none => exact absurd hf hne
  | some s' =>
      have hs'_mem := List.mem_of_find?_eq_some hf
      have hs'_pred := List.find?_some (p := fun x => rowSig tbl x == r) hf
      have hs'_eq : rowSig tbl s' = r := eq_of_beq hs'_pred
      simpa only [rowRep, hf, Option.getD_some] using And.intro hs'_mem hs'_eq

/-- Canonical hypothesis DFA `tableToDFA tbl hpos` constructed from an observation table
`tbl`: states are `Fin (distinctRows tbl)`, start state is `[[]]`, transitions follow
`rowRep` extended by one symbol, and acceptance reads `T(rowRep i)`. -/
def tableToDFA {α : Type} (tbl : ObsTable α) (hpos : 0 < distinctRows tbl) :
    AngDFA α (Fin (distinctRows tbl)) where
  start := rowIndex tbl hpos (rowSig tbl [])
  step i a :=
    let s := rowRep tbl ((distinctRowList tbl)[i.val]'i.isLt)
    rowIndex tbl hpos (rowSig tbl (s ++ [a]))
  accept i := tbl.T (rowRep tbl ((distinctRowList tbl)[i.val]'i.isLt))

private theorem prefixClosed_init {α : Type} {S : List (List α)} (hPC : PrefixClosed S)
    {u : List α} {a : α} (hmem : u ++ [a] ∈ S) : u ∈ S :=
  hPC (u ++ [a]) hmem u (List.prefix_append u [a])

private theorem suffixClosed_tail {α : Type} {E : List (List α)} (hSC : SuffixClosed E)
    {a : α} {e : List α} (hmem : a :: e ∈ E) : e ∈ E :=
  hSC (a :: e) hmem e (List.suffix_cons a e)

/-- On any closed, consistent, prefix-closed table with `[] ∈ tbl.S`, running
`tableToDFA` on any `s ∈ tbl.S` reaches the state `rowIndex tbl hpos (rowSig tbl s)`. -/
theorem tableToDFA_run_of_mem {α : Type} (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (tbl : ObsTable α)
    (hValid : ValidTable tbl) (hCons : IsConsistent alpha tbl)
    (hpos : 0 < distinctRows tbl) :
    ∀ s ∈ tbl.S, (tableToDFA tbl hpos).run s = rowIndex tbl hpos (rowSig tbl s) := by
  intro s
  induction s using List.reverseRecOn with
  | nil =>
      intro _
      rfl
  | append_singleton u a ih =>
      intro hua
      have hu : u ∈ tbl.S := prefixClosed_init hValid.2.2.1 hua
      have ih_u := ih hu
      rw [AngDFA.run_snoc, ih_u]
      dsimp only [tableToDFA]
      have hru : rowSig tbl u ∈ distinctRowList tbl :=
        (mem_distinctRowList_iff tbl _).mpr ⟨u, hu, rfl⟩
      have hidx := getElem_rowIndex tbl hpos hru
      let sRep := rowRep tbl ((distinctRowList tbl)[(rowIndex tbl hpos (rowSig tbl u)).val]'
        (rowIndex tbl hpos (rowSig tbl u)).isLt)
      have hsRep_spec : sRep ∈ tbl.S ∧ rowSig tbl sRep = rowSig tbl u := by
        have h := rowRep_spec tbl hru
        simpa only [sRep, hidx] using h
      have hcons_ua : rowSig tbl (sRep ++ [a]) = rowSig tbl (u ++ [a]) :=
        hCons sRep hsRep_spec.1 u hu hsRep_spec.2 a (halpha a)
      rw [hcons_ua]

private theorem tableToDFA_runFrom_rowIndex_eq {α : Type} (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (tbl : ObsTable α)
    (hValid : ValidTable tbl) (hClosed : IsClosed alpha tbl)
    (hpos : 0 < distinctRows tbl) :
    ∀ (e u : List α), e ∈ tbl.E → (∃ s ∈ tbl.S, rowSig tbl u = rowSig tbl s) →
      (tableToDFA tbl hpos).accept
        ((tableToDFA tbl hpos).runFrom (rowIndex tbl hpos (rowSig tbl u)) e) =
      tbl.T (u ++ e) := by
  intro e
  induction e with
  | nil =>
      intro u he ⟨s, hs_mem, hs_eq⟩
      rw [AngDFA.runFrom_nil]
      dsimp only [tableToDFA]
      have hru : rowSig tbl u ∈ distinctRowList tbl :=
        (mem_distinctRowList_iff tbl _).mpr ⟨s, hs_mem, hs_eq.symm⟩
      have hidx := getElem_rowIndex tbl hpos hru
      have hsRep := rowRep_spec tbl hru
      have hT_nil : tbl.T (rowRep tbl (rowSig tbl u) ++ []) = tbl.T (u ++ []) :=
        (rowSig_eq_iff tbl _ _).mp hsRep.2 [] hValid.2.1
      simp only [List.append_nil] at hT_nil ⊢
      rw [hidx]
      exact hT_nil
  | cons a e' ih =>
      intro u he ⟨s, hs_mem, hs_eq⟩
      have he' : e' ∈ tbl.E := suffixClosed_tail hValid.2.2.2 he
      rw [AngDFA.runFrom_cons]
      have hru : rowSig tbl u ∈ distinctRowList tbl :=
        (mem_distinctRowList_iff tbl _).mpr ⟨s, hs_mem, hs_eq.symm⟩
      have hidx := getElem_rowIndex tbl hpos hru
      have hsRep := rowRep_spec tbl hru
      have hstep : (tableToDFA tbl hpos).step (rowIndex tbl hpos (rowSig tbl u)) a =
          rowIndex tbl hpos (rowSig tbl (rowRep tbl (rowSig tbl u) ++ [a])) := by
        dsimp only [tableToDFA]
        rw [hidx]
      rw [hstep]
      obtain ⟨t, ht_mem, ht_eq⟩ := hClosed (rowRep tbl (rowSig tbl u)) hsRep.1 a (halpha a)
      rw [ih (rowRep tbl (rowSig tbl u) ++ [a]) he' ⟨t, ht_mem, ht_eq⟩]
      have hagree := (rowSig_eq_iff tbl _ _).mp hsRep.2 (a :: e') he
      simpa only [List.append_assoc, List.singleton_append] using hagree

/-- **Table-Consistency Soundness Theorem (`tableToDFA_agrees_on_table`):**
For any closed, consistent, valid observation table `tbl`, `tableToDFA tbl hpos` agrees
with `tbl.T` on EVERY upper entry `s ++ e` and EVERY lower entry `s ++ [a] ++ e`
(`s ∈ tbl.S`, `a ∈ alpha`, `e ∈ tbl.E`). -/
theorem tableToDFA_agrees_on_table {α : Type} (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (tbl : ObsTable α)
    (hValid : ValidTable tbl) (hClosed : IsClosed alpha tbl) (hCons : IsConsistent alpha tbl)
    (hpos : 0 < distinctRows tbl) :
    ∀ s ∈ tbl.S, ∀ e ∈ tbl.E,
      (tableToDFA tbl hpos).eval (s ++ e) = tbl.T (s ++ e) ∧
      ∀ a ∈ alpha, (tableToDFA tbl hpos).eval (s ++ [a] ++ e) = tbl.T (s ++ [a] ++ e) := by
  intro s hs e he
  constructor
  · rw [AngDFA.eval_append, tableToDFA_run_of_mem alpha halpha tbl hValid hCons hpos s hs]
    exact tableToDFA_runFrom_rowIndex_eq alpha halpha tbl hValid hClosed hpos e s he ⟨s, hs, rfl⟩
  · intro a ha
    rw [List.append_assoc, List.singleton_append, AngDFA.eval_append,
      tableToDFA_run_of_mem alpha halpha tbl hValid hCons hpos s hs]
    have hrs : rowSig tbl s ∈ distinctRowList tbl :=
      (mem_distinctRowList_iff tbl _).mpr ⟨s, hs, rfl⟩
    have hidx := getElem_rowIndex tbl hpos hrs
    have hsRep := rowRep_spec tbl hrs
    have hstep : (tableToDFA tbl hpos).runFrom
        (rowIndex tbl hpos (rowSig tbl s)) (a :: e) =
        (tableToDFA tbl hpos).runFrom
          (rowIndex tbl hpos (rowSig tbl (rowRep tbl (rowSig tbl s) ++ [a]))) e := by
      rw [AngDFA.runFrom_cons]
      dsimp only [tableToDFA]
      rw [hidx]
    rw [hstep]
    obtain ⟨t, ht_mem, ht_eq⟩ := hClosed (rowRep tbl (rowSig tbl s)) hsRep.1 a ha
    rw [tableToDFA_runFrom_rowIndex_eq alpha halpha tbl hValid hClosed hpos e _ he
      ⟨t, ht_mem, ht_eq⟩]
    have hcons_sa : rowSig tbl (rowRep tbl (rowSig tbl s) ++ [a]) = rowSig tbl (s ++ [a]) :=
      hCons _ hsRep.1 s hs hsRep.2 a ha
    have hagree := (rowSig_eq_iff tbl _ _).mp hcons_sa e he
    simpa only [List.append_assoc, List.singleton_append] using hagree

/-- Every state of `tableToDFA tbl hpos` is reached by its representative prefix `rowRep`,
and distinct states are pairwise distinguishable for `(tableToDFA tbl hpos).lang`. -/
theorem tableToDFA_minimal_for_self {α : Type} (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (tbl : ObsTable α)
    (hValid : ValidTable tbl) (hClosed : IsClosed alpha tbl) (hCons : IsConsistent alpha tbl)
    (hpos : 0 < distinctRows tbl) :
    (tableToDFA tbl hpos).IsMinimal (tableToDFA tbl hpos).lang ∧
    nerodeIndex (tableToDFA tbl hpos).lang = distinctRows tbl := by
  let M := tableToDFA tbl hpos
  let p : Fin (distinctRows tbl) → List α := fun i =>
    rowRep tbl ((distinctRowList tbl)[i.val]'i.isLt)
  have hp_dist : PairwiseDistinguishable M.lang p := by
    intro i j hij
    have hi_mem : (distinctRowList tbl)[i.val]'i.isLt ∈ distinctRowList tbl :=
      List.getElem_mem i.isLt
    have hj_mem : (distinctRowList tbl)[j.val]'j.isLt ∈ distinctRowList tbl :=
      List.getElem_mem j.isLt
    have hi_spec := rowRep_spec tbl hi_mem
    have hj_spec := rowRep_spec tbl hj_mem
    have hrow_ne : rowSig tbl (p i) ≠ rowSig tbl (p j) := by
      intro heq
      apply hij
      apply Fin.ext
      rw [hi_spec.2, hj_spec.2] at heq
      exact (distinctRowList_nodup tbl).getElem_inj_iff.mp heq
    have hex : ∃ e ∈ tbl.E, tbl.T (p i ++ e) ≠ tbl.T (p j ++ e) := by
      by_contra hnot
      apply hrow_ne
      rw [rowSig_eq_iff]
      intro e he
      by_contra hne
      exact hnot ⟨e, he, hne⟩
    obtain ⟨e, he_mem, he_ne⟩ := hex
    refine ⟨e, ?_⟩
    have h1 := (tableToDFA_agrees_on_table alpha halpha tbl hValid hClosed hCons hpos
      (p i) hi_spec.1 e he_mem).1
    have h2 := (tableToDFA_agrees_on_table alpha halpha tbl hValid hClosed hCons hpos
      (p j) hj_spec.1 e he_mem).1
    change M.eval (p i ++ e) ≠ M.eval (p j ++ e)
    rw [h1, h2]
    exact he_ne
  have hner_ge : distinctRows tbl ≤ nerodeIndex M.lang := by
    have _hfin := (dfa_card_ge_nerodeIndex M (rfl : M.lang = M.lang)).1
    exact pairwiseDistinguishable_le_nerodeIndex p hp_dist
  have hner_le : nerodeIndex M.lang ≤ distinctRows tbl := by
    simpa only [Fintype.card_fin] using (dfa_card_ge_nerodeIndex M (rfl : M.lang = M.lang)).2.2
  have hner_eq : nerodeIndex M.lang = distinctRows tbl := Nat.le_antisymm hner_le hner_ge
  refine ⟨⟨rfl, fun Q' _ M' hM' => ?_⟩, hner_eq⟩
  rw [Fintype.card_fin, ← hner_eq]
  exact (dfa_card_ge_nerodeIndex M' hM').2.2

/-! ## Section 3: Strict-Progress Monotonicity & Myhill–Nerode Upper Ceiling -/

private theorem nodup_length_le_of_inj_image {β γ : Type} [DecidableEq γ]
    {xs : List β} {ys : List γ} (f : β → γ) (hnd : xs.Nodup)
    (hmaps : ∀ x ∈ xs, f x ∈ ys) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
      obtain ⟨ha_not, hxs_nd⟩ := List.nodup_cons.mp hnd
      have ha_in : f a ∈ ys := hmaps a List.mem_cons_self
      have hmaps' : ∀ x ∈ xs, f x ∈ ys.erase (f a) := by
        intro x hx
        have hxa : x ≠ a := fun h => ha_not (h ▸ hx)
        have hfx : f x ≠ f a := fun h => hxa (hinj x (List.mem_cons_of_mem a hx) a
          List.mem_cons_self h)
        exact (List.mem_erase_of_ne hfx).mpr (hmaps x (List.mem_cons_of_mem a hx))
      have hinj' : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y := fun x hx y hy hxy =>
        hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy
      have hlen_erase : (ys.erase (f a)).length + 1 = ys.length := by
        have h1 := List.length_erase_of_mem ha_in
        have h2 := List.length_pos_of_mem ha_in
        omega
      have hrec := ih hxs_nd hmaps' hinj'
      simp only [List.length_cons]
      omega

private theorem nodup_length_lt_of_inj_image_extra {β γ : Type} [DecidableEq γ]
    {xs : List β} {ys : List γ} (f : β → γ) (z : γ) (hnd : xs.Nodup)
    (hmaps : ∀ x ∈ xs, f x ∈ ys) (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y)
    (hz_in : z ∈ ys) (hz_not : ∀ x ∈ xs, f x ≠ z) :
    xs.length + 1 ≤ ys.length := by
  have hmaps_erase : ∀ x ∈ xs, f x ∈ ys.erase z := fun x hx =>
    (List.mem_erase_of_ne (hz_not x hx)).mpr (hmaps x hx)
  have hle := nodup_length_le_of_inj_image f hnd hmaps_erase hinj
  have hlen_erase : (ys.erase z).length + 1 = ys.length := by
    have h1 := List.length_erase_of_mem hz_in
    have h2 := List.length_pos_of_mem hz_in
    omega
  omega

/-- Monotonicity of `distinctRows` under enlarging `S` and `E` while holding `T` fixed. -/
theorem distinctRows_mono {α : Type} {tbl₁ tbl₂ : ObsTable α}
    (hS : ∀ s ∈ tbl₁.S, s ∈ tbl₂.S) (hE : ∀ e ∈ tbl₁.E, e ∈ tbl₂.E)
    (hT : tbl₁.T = tbl₂.T) :
    distinctRows tbl₁ ≤ distinctRows tbl₂ := by
  unfold distinctRows
  let f : List Bool → List Bool := fun r => rowSig tbl₂ (rowRep tbl₁ r)
  refine nodup_length_le_of_inj_image f (distinctRowList_nodup tbl₁) ?_ ?_
  · intro r hr
    have hrep := rowRep_spec tbl₁ hr
    exact (mem_distinctRowList_iff tbl₂ _).mpr ⟨rowRep tbl₁ r, hS _ hrep.1, rfl⟩
  · intro r₁ hr₁ r₂ hr₂ hfeq
    have h1 := rowRep_spec tbl₁ hr₁
    have h2 := rowRep_spec tbl₁ hr₂
    rw [← h1.2, ← h2.2, rowSig_eq_iff]
    intro e he
    have he2 := (rowSig_eq_iff tbl₂ _ _).mp hfeq e (hE e he)
    simpa only [hT] using he2

/-- One closing step: prepending `s ++ [a]` to `tbl.S`. -/
def closeStep {α : Type} (tbl : ObsTable α) (s : List α) (a : α) : ObsTable α :=
  ⟨(s ++ [a]) :: tbl.S, tbl.E, tbl.T⟩

/-- `closeStep` preserves `ValidTable` whenever `s ∈ tbl.S`. -/
theorem closeStep_preserves_valid {α : Type} {tbl : ObsTable α} {s : List α} {a : α}
    (hValid : ValidTable tbl) (hs : s ∈ tbl.S) :
    ValidTable (closeStep tbl s a) := by
  refine ⟨List.mem_cons_of_mem _ hValid.1, hValid.2.1, ?_, hValid.2.2.2⟩
  intro x hx p hp
  rcases List.mem_cons.mp hx with rfl | hx'
  · rcases hp with ⟨t, ht⟩
    cases t with
    | nil =>
        have hpeq : p = s ++ [a] := by simpa using ht
        subst hpeq
        exact List.mem_cons_self
    | cons b t' =>
        have hlen : p.length ≤ s.length := by
          have hl := congrArg List.length ht
          simp only [List.length_append, List.length_cons, List.length_nil] at hl
          omega
        have hp_pref : p <+: s := by
          have htake := congrArg (List.take p.length) ht
          rw [List.take_left, List.take_append_of_le_length hlen] at htake
          exact htake ▸ List.take_prefix p.length s
        exact List.mem_cons_of_mem _ (hValid.2.2.1 s hs p hp_pref)
  · exact List.mem_cons_of_mem _ (hValid.2.2.1 x hx' p hp)

/-- **Strict Progress 1 (`closeStep_increases_distinctRows`):**
Closing an unclosed transition `(s, a)` strictly increases `distinctRows` by exactly `1`. -/
theorem closeStep_increases_distinctRows {α : Type} (tbl : ObsTable α) (s : List α) (a : α)
    (hnew : ∀ s' ∈ tbl.S, rowSig tbl (s ++ [a]) ≠ rowSig tbl s') :
    distinctRows (closeStep tbl s a) = distinctRows tbl + 1 := by
  have hnot_mem : rowSig tbl (s ++ [a]) ∉ tbl.S.map (rowSig tbl) := by
    intro hm
    obtain ⟨s', hs', heq⟩ := List.mem_map.mp hm
    exact hnew s' hs' heq.symm
  unfold distinctRows distinctRowList closeStep
  dsimp only
  change ((rowSig tbl (s ++ [a]) :: tbl.S.map (rowSig tbl)).dedup).length =
    ((tbl.S.map (rowSig tbl)).dedup).length + 1
  rw [List.dedup_cons_of_notMem hnot_mem, List.length_cons]

/-- One consistency-resolution step: prepending `a :: e` to `tbl.E`. -/
def consistentStep {α : Type} (tbl : ObsTable α) (a : α) (e : List α) : ObsTable α :=
  ⟨tbl.S, (a :: e) :: tbl.E, tbl.T⟩

/-- `consistentStep` preserves `ValidTable` whenever `e ∈ tbl.E`. -/
theorem consistentStep_preserves_valid {α : Type} {tbl : ObsTable α} {a : α} {e : List α}
    (hValid : ValidTable tbl) (he : e ∈ tbl.E) :
    ValidTable (consistentStep tbl a e) := by
  refine ⟨hValid.1, List.mem_cons_of_mem _ hValid.2.1, hValid.2.2.1, ?_⟩
  intro x hx q hq
  rcases List.mem_cons.mp hx with rfl | hx'
  · rcases List.suffix_cons_iff.mp hq with rfl | hq_e
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hValid.2.2.2 e he q hq_e)
  · exact List.mem_cons_of_mem _ (hValid.2.2.2 x hx' q hq)

/-- **Strict Progress 2 (`consistentStep_increases_distinctRows`):**
Adding `a :: e` to `tbl.E` for any consistency witness `(s₁, s₂, a, e)` strictly increases
`distinctRows` by at least `1`. -/
theorem consistentStep_increases_distinctRows {α : Type} (tbl : ObsTable α)
    {s₁ s₂ : List α} {a : α} {e : List α}
    (hs₁ : s₁ ∈ tbl.S) (hs₂ : s₂ ∈ tbl.S)
    (hrow : rowSig tbl s₁ = rowSig tbl s₂)
    (hdiff : tbl.T (s₁ ++ [a] ++ e) ≠ tbl.T (s₂ ++ [a] ++ e)) :
    distinctRows tbl + 1 ≤ distinctRows (consistentStep tbl a e) := by
  let tbl' := consistentStep tbl a e
  let f : List Bool → List Bool := fun r => rowSig tbl' (rowRep tbl r)
  have hmaps : ∀ r ∈ distinctRowList tbl, f r ∈ distinctRowList tbl' := by
    intro r hr
    have hrep := rowRep_spec tbl hr
    exact (mem_distinctRowList_iff tbl' _).mpr ⟨rowRep tbl r, hrep.1, rfl⟩
  have hinj : ∀ r₁ ∈ distinctRowList tbl, ∀ r₂ ∈ distinctRowList tbl, f r₁ = f r₂ → r₁ = r₂ := by
    intro r₁ hr₁ r₂ hr₂ hfeq
    have h1 := rowRep_spec tbl hr₁
    have h2 := rowRep_spec tbl hr₂
    rw [← h1.2, ← h2.2, rowSig_eq_iff]
    intro x hx
    exact (rowSig_eq_iff tbl' _ _).mp hfeq x (List.mem_cons_of_mem _ hx)
  have h1_mem : rowSig tbl' s₁ ∈ distinctRowList tbl' :=
    (mem_distinctRowList_iff tbl' _).mpr ⟨s₁, hs₁, rfl⟩
  have h2_mem : rowSig tbl' s₂ ∈ distinctRowList tbl' :=
    (mem_distinctRowList_iff tbl' _).mpr ⟨s₂, hs₂, rfl⟩
  have hne_s1_s2 : rowSig tbl' s₁ ≠ rowSig tbl' s₂ := by
    intro heq
    have hhead := congrArg List.head? heq
    dsimp only [tbl', rowSig, consistentStep] at hhead
    simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hhead
    apply hdiff
    simpa only [List.append_assoc, List.singleton_append] using hhead
  let r0 := rowSig tbl s₁
  have hr0_mem : r0 ∈ distinctRowList tbl := (mem_distinctRowList_iff tbl _).mpr ⟨s₁, hs₁, rfl⟩
  have hnot_both : (∀ r ∈ distinctRowList tbl, f r ≠ rowSig tbl' s₁) ∨
      (∀ r ∈ distinctRowList tbl, f r ≠ rowSig tbl' s₂) := by
    by_cases hmatch : f r0 = rowSig tbl' s₁
    · right
      intro r hr heq
      have h_old : r = r0 := by
        have hr_spec := rowRep_spec tbl hr
        have heq_old := (rowSig_eq_iff tbl (rowRep tbl r) s₂).mpr (fun x hx =>
          (rowSig_eq_iff tbl' _ _).mp heq x (List.mem_cons_of_mem _ hx))
        rw [← hr_spec.2, heq_old, ← hrow]
      subst h_old
      exact hne_s1_s2 (hmatch.symm.trans heq)
    · left
      intro r hr heq
      have h_old : r = r0 := by
        have hr_spec := rowRep_spec tbl hr
        have heq_old := (rowSig_eq_iff tbl (rowRep tbl r) s₁).mpr (fun x hx =>
          (rowSig_eq_iff tbl' _ _).mp heq x (List.mem_cons_of_mem _ hx))
        rw [← hr_spec.2, heq_old]
      subst h_old
      exact hmatch heq
  unfold distinctRows
  rcases hnot_both with hnot1 | hnot2
  · exact nodup_length_lt_of_inj_image_extra f (rowSig tbl' s₁)
      (distinctRowList_nodup tbl) hmaps hinj h1_mem hnot1
  · exact nodup_length_lt_of_inj_image_extra f (rowSig tbl' s₂)
      (distinctRowList_nodup tbl) hmaps hinj h2_mem hnot2

/-- Add all prefixes of `γ` that are not yet in `S` (preserving order and deduplication). -/
def addPrefixesList {α : Type} [DecidableEq α] (S : List (List α)) (γ : List α) :
    List (List α) :=
  (List.range (γ.length + 1)).foldl
    (fun acc i => let p := γ.take i; if acc.contains p then acc else p :: acc) S

private theorem mem_addPrefixesList_mono {α : Type} [DecidableEq α]
    (S : List (List α)) (γ : List α) {x : List α} (hx : x ∈ S) :
    x ∈ addPrefixesList S γ := by
  unfold addPrefixesList
  suffices h : ∀ (ks : List Nat) (acc : List (List α)), x ∈ acc →
      x ∈ ks.foldl (fun acc0 i => let p := γ.take i; if acc0.contains p then acc0 else p :: acc0)
        acc from h _ S hx
  intro ks
  induction ks with
  | nil => intro acc hacc; exact hacc
  | cons k ks ih =>
      intro acc hacc
      simp only [List.foldl_cons]
      apply ih
      split_ifs
      · exact hacc
      · exact List.mem_cons_of_mem _ hacc

/-- Every prefix `p <+: γ` is contained in `addPrefixesList S γ`. -/
theorem prefix_mem_addPrefixesList {α : Type} [DecidableEq α]
    (S : List (List α)) (γ : List α) {p : List α} (hp : p <+: γ) :
    p ∈ addPrefixesList S γ := by
  have hlen : p.length ≤ γ.length := List.IsPrefix.length_le hp
  obtain ⟨t, ht⟩ := hp
  have hp_eq : γ.take p.length = p := by
    rw [← ht, List.take_left']
    rfl
  have hi_mem : p.length ∈ List.range (γ.length + 1) := by
    rw [List.mem_range]
    omega
  unfold addPrefixesList
  suffices h : ∀ (ks : List Nat) (acc : List (List α)),
      (p.length ∈ ks ∨ p ∈ acc) →
      p ∈ ks.foldl (fun acc0 i => let q := γ.take i; if acc0.contains q then acc0 else q :: acc0)
        acc from h _ S (Or.inl hi_mem)
  intro ks
  induction ks with
  | nil =>
      intro acc h
      rcases h with h0 | hacc
      · exact False.elim (List.not_mem_nil h0)
      · exact hacc
  | cons k ks ih =>
      intro acc h
      simp only [List.foldl_cons]
      apply ih
      rcases h with hk | hacc
      · rcases List.mem_cons.mp hk with rfl | hk'
        · right
          rw [hp_eq]
          split_ifs with hct
          · exact List.contains_iff_mem.mp hct
          · exact List.mem_cons_self
        · left; exact hk'
      · right
        split_ifs
        · exact hacc
        · exact List.mem_cons_of_mem _ hacc

/-- Prefix addition increases `S.length` by at most `γ.length + 1` (and at most `γ.length`
when `[] ∈ S`). -/
theorem addPrefixesList_length_le {α : Type} [DecidableEq α]
    (S : List (List α)) (γ : List α) (hNil : [] ∈ S) :
    (addPrefixesList S γ).length ≤ S.length + γ.length := by
  unfold addPrefixesList
  rw [List.range_succ_eq_map, List.foldl_cons, List.take_zero]
  have hct : S.contains ([] : List α) = true := List.contains_iff_mem.mpr hNil
  simp only [hct, ↓reduceIte]
  suffices h : ∀ (ks : List Nat) (acc : List (List α)),
      (ks.foldl (fun acc0 i => let p := γ.take i; if acc0.contains p then acc0 else p :: acc0)
        acc).length ≤ acc.length + ks.length by
    have hlen := h ((List.range γ.length).map Nat.succ) S
    simpa only [List.length_map, List.length_range] using hlen
  intro ks
  induction ks with
  | nil => intro acc; simp
  | cons k ks ih =>
      intro acc
      simp only [List.foldl_cons, List.length_cons]
      have h1 := ih (if acc.contains (γ.take k) then acc else γ.take k :: acc)
      split_ifs at h1 ⊢ <;> simp only [List.length_cons] at h1 ⊢ <;> omega

/-- `addPrefixesList S γ` preserves `PrefixClosed` when `S` is prefix-closed. -/
theorem addPrefixesList_prefixClosed {α : Type} [DecidableEq α]
    (S : List (List α)) (γ : List α) (hPC : PrefixClosed S) :
    PrefixClosed (addPrefixesList S γ) := by
  intro s hs p hp
  have hmem : ∀ (ks : List Nat) (acc : List (List α)),
      (∀ x ∈ acc, x ∈ S ∨ x <+: γ) →
      ∀ x ∈ ks.foldl (fun acc0 i =>
        let q := γ.take i; if acc0.contains q then acc0 else q :: acc0) acc,
      x ∈ S ∨ x <+: γ := by
    intro ks
    induction ks with
    | nil => intro acc hacc x hx; exact hacc x hx
    | cons k ks ih =>
        intro acc hacc
        simp only [List.foldl_cons]
        apply ih
        intro x hx
        split_ifs at hx
        · exact hacc x hx
        · rcases List.mem_cons.mp hx with rfl | hx'
          · exact Or.inr (List.take_prefix k γ)
          · exact hacc x hx'
  rcases hmem (List.range (γ.length + 1)) S (fun x hx => Or.inl hx) s hs with hs_S | hs_pref
  · exact mem_addPrefixesList_mono S γ (hPC s hs_S p hp)
  · exact prefix_mem_addPrefixesList S γ (hp.trans hs_pref)

/-- Prepending all prefixes of counterexample `γ` into `tbl.S`. -/
def addCounterexample {α : Type} [DecidableEq α] (tbl : ObsTable α) (γ : List α) :
    ObsTable α :=
  ⟨addPrefixesList tbl.S γ, tbl.E, tbl.T⟩

/-- `addCounterexample` preserves `ValidTable`. -/
theorem addCounterexample_preserves_valid {α : Type} [DecidableEq α]
    {tbl : ObsTable α} (hValid : ValidTable tbl) (γ : List α) :
    ValidTable (addCounterexample tbl γ) :=
  ⟨mem_addPrefixesList_mono tbl.S γ hValid.1, hValid.2.1,
    addPrefixesList_prefixClosed tbl.S γ hValid.2.2.1, hValid.2.2.2⟩

/-- **Upper Ceiling (`distinctRows_le_nerodeIndex`):**
Whenever `tbl.T` agrees with a regular language `L` on all table entries `s ++ e`
(`s ∈ tbl.S`, `e ∈ tbl.E`), `distinctRows tbl ≤ nerodeIndex L` (and `≤ Fintype.card Q`
for any DFA accepting `L`). -/
theorem distinctRows_le_nerodeIndex {α : Type} (tbl : ObsTable α) (L : List α → Bool)
    (hAgree : ∀ s ∈ tbl.S, ∀ e ∈ tbl.E, tbl.T (s ++ e) = L (s ++ e)) :
    (∀ (Q : Type) [Fintype Q] (M : AngDFA α Q), M.lang = L →
      distinctRows tbl ≤ Fintype.card Q) ∧
    (AngDFA.IsRegularLang L → distinctRows tbl ≤ nerodeIndex L) := by
  let ps : List (List α) := (distinctRowList tbl).map (rowRep tbl)
  have hps_len : ps.length = distinctRows tbl := by
    simp only [ps, List.length_map, distinctRows]
  have hps_dist : PairwiseDistinguishableList L ps := by
    intro i j hij
    have hi_lt : i.val < (distinctRowList tbl).length := by simpa [ps] using i.isLt
    have hj_lt : j.val < (distinctRowList tbl).length := by simpa [ps] using j.isLt
    have hi_mem : (distinctRowList tbl)[i.val]'hi_lt ∈ distinctRowList tbl :=
      List.getElem_mem hi_lt
    have hj_mem : (distinctRowList tbl)[j.val]'hj_lt ∈ distinctRowList tbl :=
      List.getElem_mem hj_lt
    have hi_spec := rowRep_spec tbl hi_mem
    have hj_spec := rowRep_spec tbl hj_mem
    have hps_i : ps[i.val] = rowRep tbl ((distinctRowList tbl)[i.val]'hi_lt) := by
      simp [ps]
    have hps_j : ps[j.val] = rowRep tbl ((distinctRowList tbl)[j.val]'hj_lt) := by
      simp [ps]
    have hne_row : rowSig tbl ps[i.val] ≠ rowSig tbl ps[j.val] := by
      intro heq
      apply hij
      apply Fin.ext
      rw [hps_i, hps_j, hi_spec.2, hj_spec.2] at heq
      exact (distinctRowList_nodup tbl).getElem_inj_iff.mp heq
    have hex : ∃ e ∈ tbl.E, tbl.T (ps[i.val] ++ e) ≠ tbl.T (ps[j.val] ++ e) := by
      by_contra hnot
      apply hne_row
      rw [rowSig_eq_iff]
      intro e he
      by_contra hne
      exact hnot ⟨e, he, hne⟩
    obtain ⟨e, he_mem, he_ne⟩ := hex
    refine ⟨e, ?_⟩
    have hsi : ps[i.val] ∈ tbl.S := hps_i ▸ hi_spec.1
    have hsj : ps[j.val] ∈ tbl.S := hps_j ▸ hj_spec.1
    change L (ps[i.val] ++ e) ≠ L (ps[j.val] ++ e)
    rw [← hAgree _ hsi e he_mem, ← hAgree _ hsj e he_mem]
    exact he_ne
  constructor
  · intro Q _ M hM
    rw [← hps_len]
    exact pairwiseDistinguishableList_length_le M hM ps hps_dist
  · intro hReg
    have _hfin := (regular_nerodeState_finite hReg).1
    rw [← hps_len]
    exact pairwiseDistinguishable_le_nerodeIndex (fun i : Fin ps.length => ps[i]) hps_dist

private theorem take_succ_eq_append {α : Type} :
    ∀ {l : List α} {k : Nat} (hk : k < l.length), l.take (k + 1) = l.take k ++ [l[k]'hk]
  | [], _, hk => by simp at hk
  | _ :: _, 0, _ => rfl
  | x :: xs, k + 1, hk => by
      have ih := take_succ_eq_append (l := xs) (k := k) (Nat.succ_lt_succ_iff.mp hk)
      simp only [List.take_succ_cons, List.getElem_cons_succ, ih, List.cons_append]

/-- **Strict Progress 3 (`counterexample_increases_distinctRows`):**
Suppose `tbl` is closed, consistent, and valid, `tbl.T` agrees with `L` on `γ`,
and `γ` is a counterexample where `(tableToDFA tbl hpos).eval γ ≠ L γ`.
Then ANY closed, consistent extension `tbl'` containing `tbl.S`, all prefixes of `γ`,
and `tbl.E` (with `tbl'.T` agreeing with `tbl.T` everywhere and `tbl'.E ⊇ tbl.E`)
satisfies `distinctRows tbl + 1 ≤ distinctRows tbl'`. -/
theorem counterexample_increases_distinctRows {α : Type} (alpha : List α)
    (halpha : ∀ a : α, a ∈ alpha) (tbl tbl' : ObsTable α) (L : List α → Bool) (γ : List α)
    (hValid : ValidTable tbl) (hClosed : IsClosed alpha tbl) (hCons : IsConsistent alpha tbl)
    (hpos : 0 < distinctRows tbl)
    (hAgree_γ : tbl.T γ = L γ)
    (hCE : (tableToDFA tbl hpos).eval γ ≠ L γ)
    (hS_sub : ∀ s ∈ tbl.S, s ∈ tbl'.S)
    (hPref_sub : ∀ p : List α, p <+: γ → p ∈ tbl'.S)
    (hE_sub : ∀ e ∈ tbl.E, e ∈ tbl'.E)
    (hT_agree : ∀ w, tbl'.T w = tbl.T w)
    (hCons' : IsConsistent alpha tbl') :
    distinctRows tbl + 1 ≤ distinctRows tbl' := by
  have hT_eq : tbl.T = tbl'.T := funext fun w => (hT_agree w).symm
  have hle : distinctRows tbl ≤ distinctRows tbl' :=
    distinctRows_mono hS_sub hE_sub hT_eq
  by_contra hlt
  have heq_card : distinctRows tbl' = distinctRows tbl := by omega
  have h_all_in_old : ∀ x ∈ tbl'.S, ∃ s ∈ tbl.S, rowSig tbl' x = rowSig tbl' s := by
    intro x hx
    by_contra hnot
    have hmaps : ∀ r ∈ distinctRowList tbl,
        rowSig tbl' (rowRep tbl r) ∈ distinctRowList tbl' := fun r hr =>
      (mem_distinctRowList_iff tbl' _).mpr ⟨rowRep tbl r, hS_sub _ (rowRep_spec tbl hr).1, rfl⟩
    have hinj : ∀ r₁ ∈ distinctRowList tbl, ∀ r₂ ∈ distinctRowList tbl,
        rowSig tbl' (rowRep tbl r₁) = rowSig tbl' (rowRep tbl r₂) → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      have h1 := rowRep_spec tbl hr₁
      have h2 := rowRep_spec tbl hr₂
      rw [← h1.2, ← h2.2, rowSig_eq_iff]
      intro e he
      have he2 := (rowSig_eq_iff tbl' _ _).mp hfeq e (hE_sub e he)
      simpa only [hT_eq] using he2
    have hx_mem : rowSig tbl' x ∈ distinctRowList tbl' :=
      (mem_distinctRowList_iff tbl' _).mpr ⟨x, hx, rfl⟩
    have hx_not : ∀ r ∈ distinctRowList tbl, rowSig tbl' (rowRep tbl r) ≠ rowSig tbl' x := by
      intro r hr heq
      exact hnot ⟨rowRep tbl r, (rowRep_spec tbl hr).1, heq.symm⟩
    have hlt_strict := nodup_length_lt_of_inj_image_extra
      (fun r => rowSig tbl' (rowRep tbl r)) (rowSig tbl' x)
      (distinctRowList_nodup tbl) hmaps hinj hx_mem hx_not
    change distinctRows tbl + 1 ≤ distinctRows tbl' at hlt_strict
    omega
  have h_old_eq_imp_new : ∀ s₁ ∈ tbl.S, ∀ s₂ ∈ tbl.S,
      rowSig tbl s₁ = rowSig tbl s₂ → rowSig tbl' s₁ = rowSig tbl' s₂ := by
    intro s₁ hs₁ s₂ hs₂ hrow
    by_contra hne_new
    let f : List Bool → List Bool := fun r => rowSig tbl' (rowRep tbl r)
    have hmaps : ∀ r ∈ distinctRowList tbl, f r ∈ distinctRowList tbl' := fun r hr =>
      (mem_distinctRowList_iff tbl' _).mpr ⟨rowRep tbl r, hS_sub _ (rowRep_spec tbl hr).1, rfl⟩
    have hinj : ∀ r₁ ∈ distinctRowList tbl, ∀ r₂ ∈ distinctRowList tbl,
        f r₁ = f r₂ → r₁ = r₂ := by
      intro r₁ hr₁ r₂ hr₂ hfeq
      have h1 := rowRep_spec tbl hr₁
      have h2 := rowRep_spec tbl hr₂
      rw [← h1.2, ← h2.2, rowSig_eq_iff]
      intro e he
      have he2 := (rowSig_eq_iff tbl' _ _).mp hfeq e (hE_sub e he)
      simpa only [hT_eq] using he2
    let r0 := rowSig tbl s₁
    have hr0_mem : r0 ∈ distinctRowList tbl := (mem_distinctRowList_iff tbl _).mpr ⟨s₁, hs₁, rfl⟩
    have h1_mem : rowSig tbl' s₁ ∈ distinctRowList tbl' :=
      (mem_distinctRowList_iff tbl' _).mpr ⟨s₁, hS_sub s₁ hs₁, rfl⟩
    have h2_mem : rowSig tbl' s₂ ∈ distinctRowList tbl' :=
      (mem_distinctRowList_iff tbl' _).mpr ⟨s₂, hS_sub s₂ hs₂, rfl⟩
    have hnot_both : (∀ r ∈ distinctRowList tbl, f r ≠ rowSig tbl' s₁) ∨
        (∀ r ∈ distinctRowList tbl, f r ≠ rowSig tbl' s₂) := by
      by_cases hmatch : f r0 = rowSig tbl' s₁
      · right
        intro r hr heq
        have h_old : r = r0 := by
          have hr_spec := rowRep_spec tbl hr
          have heq_old := (rowSig_eq_iff tbl (rowRep tbl r) s₂).mpr (fun e he => by
            have h' := (rowSig_eq_iff tbl' _ _).mp heq e (hE_sub e he)
            simpa only [hT_eq] using h')
          rw [← hr_spec.2, heq_old, ← hrow]
        subst h_old
        exact hne_new (hmatch.symm.trans heq)
      · left
        intro r hr heq
        have h_old : r = r0 := by
          have hr_spec := rowRep_spec tbl hr
          have heq_old := (rowSig_eq_iff tbl (rowRep tbl r) s₁).mpr (fun e he => by
            have h' := (rowSig_eq_iff tbl' _ _).mp heq e (hE_sub e he)
            simpa only [hT_eq] using h')
          rw [← hr_spec.2, heq_old]
        subst h_old
        exact hmatch heq
    have hlt_strict : distinctRows tbl + 1 ≤ distinctRows tbl' := by
      unfold distinctRows
      rcases hnot_both with hnot1 | hnot2
      · exact nodup_length_lt_of_inj_image_extra f (rowSig tbl' s₁)
          (distinctRowList_nodup tbl) hmaps hinj h1_mem hnot1
      · exact nodup_length_lt_of_inj_image_extra f (rowSig tbl' s₂)
          (distinctRowList_nodup tbl) hmaps hinj h2_mem hnot2
    omega
  have hcons_old_on_S' : ∀ x₁ ∈ tbl'.S, ∀ x₂ ∈ tbl'.S,
      rowSig tbl x₁ = rowSig tbl x₂ → ∀ a ∈ alpha,
      rowSig tbl (x₁ ++ [a]) = rowSig tbl (x₂ ++ [a]) := by
    intro x₁ hx₁ x₂ hx₂ hrow_old a ha
    obtain ⟨s₁, hs₁, h1_eq⟩ := h_all_in_old x₁ hx₁
    obtain ⟨s₂, hs₂, h2_eq⟩ := h_all_in_old x₂ hx₂
    have hrow_s12 : rowSig tbl s₁ = rowSig tbl s₂ := by
      rw [rowSig_eq_iff]
      intro e he
      have ha1 := (rowSig_eq_iff tbl' _ _).mp h1_eq e (hE_sub e he)
      have ha2 := (rowSig_eq_iff tbl' _ _).mp h2_eq e (hE_sub e he)
      have h12 := (rowSig_eq_iff tbl _ _).mp hrow_old e he
      simp only [hT_agree] at ha1 ha2
      exact ha1.symm.trans (h12.trans ha2)
    have hnew_s12 := h_old_eq_imp_new s₁ hs₁ s₂ hs₂ hrow_s12
    have hnew_x12 : rowSig tbl' x₁ = rowSig tbl' x₂ :=
      h1_eq.trans (hnew_s12.trans h2_eq.symm)
    have hext := hCons' x₁ hx₁ x₂ hx₂ hnew_x12 a ha
    rw [rowSig_eq_iff]
    intro e he
    have he' := (rowSig_eq_iff tbl' _ _).mp hext e (hE_sub e he)
    simpa only [hT_agree] using he'
  let M := tableToDFA tbl hpos
  have hpref_inv : ∀ k : Nat, k ≤ γ.length →
      ∃ s ∈ tbl.S,
        M.run (γ.take k) = rowIndex tbl hpos (rowSig tbl s) ∧
        rowSig tbl (γ.take k) = rowSig tbl s := by
    intro k hk
    induction k with
    | zero =>
        exact ⟨[], hValid.1, rfl, rfl⟩
    | succ k ih =>
        have hk_le : k ≤ γ.length := Nat.le_of_lt hk
        obtain ⟨sk, hsk_mem, hsk_run, hsk_row⟩ := ih hk_le
        let a := γ[k]
        have htake_succ : γ.take (k + 1) = γ.take k ++ [a] :=
          take_succ_eq_append hk
        have hrun_succ : M.run (γ.take (k + 1)) =
            M.step (rowIndex tbl hpos (rowSig tbl sk)) a := by
          rw [htake_succ, AngDFA.run_snoc, hsk_run]
        have hrsk : rowSig tbl sk ∈ distinctRowList tbl :=
          (mem_distinctRowList_iff tbl _).mpr ⟨sk, hsk_mem, rfl⟩
        have hidx := getElem_rowIndex tbl hpos hrsk
        have hsRep := rowRep_spec tbl hrsk
        have hstep_eq : M.step (rowIndex tbl hpos (rowSig tbl sk)) a =
            rowIndex tbl hpos (rowSig tbl (rowRep tbl (rowSig tbl sk) ++ [a])) := by
          dsimp only [M, tableToDFA]
          rw [hidx]
        have hcons_rep : rowSig tbl (rowRep tbl (rowSig tbl sk) ++ [a]) =
            rowSig tbl (sk ++ [a]) :=
          hCons _ hsRep.1 sk hsk_mem hsRep.2 a (halpha a)
        obtain ⟨sk1, hsk1_mem, hsk1_eq⟩ := hClosed sk hsk_mem a (halpha a)
        have htake_k_mem : γ.take k ∈ tbl'.S := hPref_sub _ (List.take_prefix k γ)
        have htake_cons : rowSig tbl (γ.take (k + 1)) = rowSig tbl (sk ++ [a]) := by
          rw [htake_succ]
          exact hcons_old_on_S' (γ.take k) htake_k_mem sk (hS_sub sk hsk_mem)
            hsk_row a (halpha a)
        refine ⟨sk1, hsk1_mem, ?_, htake_cons.trans hsk1_eq⟩
        rw [hrun_succ, hstep_eq, hcons_rep, hsk1_eq]
  obtain ⟨sm, hsm_mem, hsm_run, hsm_row⟩ := hpref_inv γ.length (Nat.le_refl γ.length)
  have htake_all : γ.take γ.length = γ := List.take_length
  rw [htake_all] at hsm_run hsm_row
  have heval_M : M.eval γ = tbl.T (sm ++ []) := by
    have hrs : rowSig tbl sm ∈ distinctRowList tbl :=
      (mem_distinctRowList_iff tbl _).mpr ⟨sm, hsm_mem, rfl⟩
    have hidx := getElem_rowIndex tbl hpos hrs
    have hsRep := rowRep_spec tbl hrs
    have hT_nil : tbl.T (rowRep tbl (rowSig tbl sm) ++ []) = tbl.T (sm ++ []) :=
      (rowSig_eq_iff tbl _ _).mp hsRep.2 [] hValid.2.1
    change M.accept (M.run γ) = tbl.T (sm ++ [])
    rw [hsm_run]
    dsimp only [M, tableToDFA]
    rw [hidx]
    simpa only [List.append_nil] using hT_nil
  have hT_γ : tbl.T (γ ++ []) = tbl.T (sm ++ []) :=
    (rowSig_eq_iff tbl _ _).mp hsm_row [] hValid.2.1
  simp only [List.append_nil] at heval_M hT_γ
  apply hCE
  rw [heval_M, ← hT_γ, hAgree_γ]

end PNP.Ang87ObservationTableCore
