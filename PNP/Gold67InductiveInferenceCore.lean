/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Range
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.List

/-!
# Gold (1967) Inductive Inference and Language Identification in the Limit Core

This module establishes the foundational framework of E. Mark Gold, *"Language identification in the
limit"*, *Information and Control* 10(5):447–474 (May 1967), `doi:10.1016/s0019-9958(67)91165-5`,
for inductive inference of formal languages from positive presentations (*texts*) and two-sided
labeled presentations (*informants*).

## Main Definitions
- `LangFamily α` and `DecFamily α`: indexed families of languages `ℕ → Set α` and decidable
  membership predicates `ℕ → α → Bool`.
- `TextData α`, `IsTextFor L T`, `IsTotalTextFor L T`: positive data streams (with optional pause
  symbol `none` to handle both empty and nonempty languages uniformly, plus total texts `ℕ → α`
  for nonempty languages).
- `InformantData α`, `IsInformantFor L I`: complete labeled streams enumerating every `x : α`
  with its exact membership bit `x ∈ L`.
- `Learner σ`, `ConvergesTo`, `IdentifiesText`, `TxtEx`, `IdentifiesInf`, `InfEx`: identification
  in the limit (explanatory learning) from texts and from informants.
- `IsLockingSeq`: Blum–Blum locking sequences for text learners.

## Main Results
- `gold67_locking_sequence_exists`: if a learner `M` identifies `L` on every text for `L` (and `L`
  admits at least one text), then `M` has a finite locking sequence `σ` for `L`.
- `gold67_txtex_implies_infex`: every `TxtEx`-identifiable family is `InfEx`-identifiable.
- `gold67_finFamily_txtex`: every family with finite range is `TxtEx`-identifiable (hence also
  `InfEx`-identifiable).
- `gold67_finite_langs_txtex` and `gold67_finFamilyNat_txtex`: every family of finite languages,
  and in particular the computable bitmask enumeration `finFamilyNat` of all finite subsets of `ℕ`,
  is `TxtEx`-identifiable via a memorization learner.

## Scope & Prior-Art Disclosure
The definitions follow Gold (1967) together with the standard Blum–Blum locking-sequence
characterization used throughout algorithmic learning theory. Active query learning (e.g.,
membership and equivalence queries in `cslib-frontier`'s `MembershipQuery.lean`) is a distinct
paradigm from passive limit identification formalized here.
-/

namespace PNP.Gold67InductiveInferenceCore

/-! ## Section 1: Indexed Language Families -/

/-- An indexed family of languages over an alphabet/domain `α`. -/
abbrev LangFamily (α : Type) := ℕ → Set α

/-- An indexed family of decidable languages represented by Boolean membership predicates. -/
abbrev DecFamily (α : Type) := ℕ → α → Bool

/-- Interprets a decidable language family `F : DecFamily α` as a `LangFamily α`. -/
def DecFamily.toLangFamily {α : Type} (F : DecFamily α) : LangFamily α :=
  fun i => {x : α | F i x = true}

/-- Membership in `F.toLangFamily i` holds iff the Boolean decider returns `true`. -/
@[simp] theorem DecFamily.mem_toLangFamily {α : Type} (F : DecFamily α) (i : ℕ) (x : α) :
    x ∈ F.toLangFamily i ↔ F i x = true :=
  Iff.rfl

/-- A language `L` belongs to the indexed family `F` if it occurs at some index `i : ℕ`. -/
def LangFamily.Contains {α : Type} (F : LangFamily α) (L : Set α) : Prop :=
  ∃ i : ℕ, F i = L

/-- `F` is a subfamily of `G` when every language in `F` also belongs to `G`. -/
def LangFamily.Subfamily {α : Type} (F G : LangFamily α) : Prop :=
  ∀ i : ℕ, G.Contains (F i)

/-- Every language at an index `i` is contained in its own family `F`. -/
theorem LangFamily.contains_self {α : Type} (F : LangFamily α) (i : ℕ) : F.Contains (F i) :=
  ⟨i, rfl⟩

/-! ## Section 2: Positive Texts, Informants, and Stream Prefixes -/

/-- A positive presentation stream with pause symbol `none`, uniformly handling `∅` and nonempty
languages. -/
abbrev TextData (α : Type) := ℕ → Option α

/-- A two-sided informant stream listing domain elements paired with their membership bit. -/
abbrev InformantData (α : Type) := ℕ → α × Bool

/-- The finite prefix of length `n` of an infinite stream `S : ℕ → σ`. -/
def prefixList {σ : Type} (S : ℕ → σ) (n : ℕ) : List σ :=
  (List.range n).map S

/-- The length of `prefixList S n` is `n`. -/
@[simp] theorem prefixList_length {σ : Type} (S : ℕ → σ) (n : ℕ) :
    (prefixList S n).length = n := by
  simp [prefixList]

/-- The empty prefix `prefixList S 0` is `[]`. -/
@[simp] theorem prefixList_zero {σ : Type} (S : ℕ → σ) :
    prefixList S 0 = [] :=
  rfl

/-- Extending a prefix by one step appends `[S n]`. -/
theorem prefixList_succ {σ : Type} (S : ℕ → σ) (n : ℕ) :
    prefixList S (n + 1) = prefixList S n ++ [S n] := by
  simp [prefixList, List.range_succ]

/-- Membership characterization for elements of `prefixList S n`. -/
theorem mem_prefixList {σ : Type} {S : ℕ → σ} {n : ℕ} {y : σ} :
    y ∈ prefixList S n ↔ ∃ k < n, S k = y := by
  simp [prefixList]

/-- A shorter prefix is a list prefix of a longer prefix of the same stream. -/
theorem prefixList_append_drop {σ : Type} (S : ℕ → σ) {m n : ℕ} (h : m ≤ n) :
    prefixList S n = prefixList S m ++ ((List.range (n - m)).map fun k => S (m + k)) := by
  have hlen : n = m + (n - m) := (Nat.add_sub_cancel' h).symm
  conv_lhs => rw [hlen]
  induction (n - m) with
  | zero => simp [prefixList]
  | succ d ih =>
      rw [← Nat.add_assoc, prefixList_succ, ih, List.range_succ, List.map_append, List.map_singleton,
        List.append_assoc]

/-- The set of domain elements appearing in a positive text stream `T`. -/
def textContent {α : Type} (T : TextData α) : Set α :=
  {x : α | ∃ n : ℕ, T n = some x}

/-- A stream `T : TextData α` is a valid positive text for `L` iff its content equals `L`. -/
def IsTextFor {α : Type} (L : Set α) (T : TextData α) : Prop :=
  textContent T = L

/-- A pause-free total stream `T : ℕ → α` is a total positive text for `L` iff its range is `L`. -/
def IsTotalTextFor {α : Type} (L : Set α) (T : ℕ → α) : Prop :=
  Set.range T = L

/-- Lifting a total stream `T : ℕ → α` via `Option.some` gives a valid text for `L` iff `T` is a
total text for `L`. -/
theorem isTotalTextFor_iff_isTextFor {α : Type} (L : Set α) (T : ℕ → α) :
    IsTotalTextFor L T ↔ IsTextFor L (fun n => some (T n)) := by
  constructor <;> intro h <;> ext x
  · rw [← h]
    simp [textContent]
  · have hx : (∃ n, some (T n) = some x) ↔ x ∈ L := by
      simpa [IsTextFor, textContent] using Set.ext_iff.mp h x
    simpa [Set.mem_range] using hx

/-- The set of domain elements appearing in a finite text prefix `σ : List (Option α)`. -/
def listContent {α : Type} (σ : List (Option α)) : Set α :=
  {x : α | some x ∈ σ}

/-- Membership in `listContent σ` holds iff `some x ∈ σ`. -/
@[simp] theorem mem_listContent {α : Type} (σ : List (Option α)) (x : α) :
    x ∈ listContent σ ↔ some x ∈ σ :=
  Iff.rfl

/-- The content of the empty prefix is `∅`. -/
@[simp] theorem listContent_nil {α : Type} : listContent ([] : List (Option α)) = ∅ := by
  ext x
  simp

/-- The content of a concatenation is the union of the contents. -/
@[simp] theorem listContent_append {α : Type} (σ τ : List (Option α)) :
    listContent (σ ++ τ) = listContent σ ∪ listContent τ := by
  ext x
  simp [listContent]

/-- Every finite prefix has finite content. -/
theorem listContent_finite {α : Type} (σ : List (Option α)) : (listContent σ).Finite := by
  have hsub : listContent σ ⊆ {x : α | x ∈ σ.filterMap id} := by
    intro x hx
    change x ∈ σ.filterMap id
    rw [List.mem_filterMap]
    exact ⟨some x, hx, rfl⟩
  exact (List.finite_toSet (σ.filterMap id)).subset hsub

/-- The content of any prefix of a valid text for `L` is a subset of `L`. -/
theorem listContent_prefixList_subset {α : Type} {L : Set α} {T : TextData α}
    (hT : IsTextFor L T) (n : ℕ) : listContent (prefixList T n) ⊆ L := by
  intro x hx
  rw [mem_listContent, mem_prefixList] at hx
  rcases hx with ⟨k, _, hk⟩
  rw [← hT]
  exact ⟨k, hk⟩

/-- Prepends a finite prefix `σ` onto an infinite stream `S`. -/
def prependSeq {σ : Type} (p : List σ) (S : ℕ → σ) : ℕ → σ :=
  fun n => if h : n < p.length then p.get ⟨n, h⟩ else S (n - p.length)

/-- The length-`p.length` prefix of `prependSeq p S` is `p` itself. -/
theorem prefixList_prependSeq_eq {σ : Type} (p : List σ) (S : ℕ → σ) :
    prefixList (prependSeq p S) p.length = p := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp [prefixList, prependSeq, hi2]

/-- Any prefix of `prependSeq p S` of length `≥ p.length` factors as `p ++ prefixList S (n - p.length)`. -/
theorem prefixList_prependSeq_ge {σ : Type} (p : List σ) (S : ℕ → σ) {n : ℕ}
    (hn : p.length ≤ n) :
    prefixList (prependSeq p S) n = p ++ prefixList S (n - p.length) := by
  rw [prefixList_append_drop _ hn, prefixList_prependSeq_eq]
  congr 1
  apply List.ext_getElem
  · simp [prefixList]
  · intro i hi1 hi2
    have hge : ¬ (p.length + i < p.length) := by omega
    simp [prefixList, prependSeq, hge]

/-- Prepending a prefix `σ` whose content lies in `L` to a valid text for `L` yields a valid text for `L`. -/
theorem isTextFor_prependSeq {α : Type} {L : Set α} {T : TextData α}
    (hT : IsTextFor L T) {σ : List (Option α)} (hσ : listContent σ ⊆ L) :
    IsTextFor L (prependSeq σ T) := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    unfold prependSeq at hn
    by_cases hlt : n < σ.length
    · simp only [hlt, ↓reduceDIte] at hn
      apply hσ
      rw [mem_listContent, ← hn]
      exact List.get_mem σ ⟨n, hlt⟩
    · simp only [hlt, ↓reduceDIte] at hn
      rw [← hT]
      exact ⟨n - σ.length, hn⟩
  · intro hx
    rw [← hT] at hx
    rcases hx with ⟨k, hk⟩
    refine ⟨σ.length + k, ?_⟩
    have hge : ¬ (σ.length + k < σ.length) := by omega
    simp [prependSeq, hge, hk]

/-- Restricts a text `T` to elements of a sublanguage `L'`, replacing elements outside `L'` with
the pause symbol `none`. -/
noncomputable def restrictText {α : Type} (L' : Set α) (T : TextData α) : TextData α :=
  fun n =>
    match T n with
    | none => none
    | some x => by
        classical
        exact if x ∈ L' then some x else none

/-- Restricting a text for `L` to any sublanguage `L' ⊆ L` produces a valid text for `L'`. -/
theorem isTextFor_restrictText {α : Type} {L L' : Set α} {T : TextData α}
    (hT : IsTextFor L T) (hsub : L' ⊆ L) :
    IsTextFor L' (restrictText L' T) := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    unfold restrictText at hn
    cases hTn : T n with
    | none => simp [hTn] at hn
    | some y =>
        simp only [hTn] at hn
        by_cases hy : y ∈ L'
        · simp [hy] at hn
          subst hn
          exact hy
        · simp [hy] at hn
  · intro hx
    have hxL : x ∈ L := hsub hx
    rw [← hT] at hxL
    rcases hxL with ⟨n, hn⟩
    refine ⟨n, ?_⟩
    unfold restrictText
    simp [hn, hx]

/-- Every language over a countable domain `α` admits a valid positive text. -/
theorem exists_text_for_countable {α : Type} [Countable α] (L : Set α) :
    ∃ T : TextData α, IsTextFor L T := by
  by_cases hne : Nonempty α
  · obtain ⟨f, hf⟩ := exists_surjective_nat α
    have hfull : IsTextFor (Set.univ : Set α) (fun n => some (f n)) := by
      ext x
      change (∃ n, some (f n) = some x) ↔ True
      simp [hf x]
    exact ⟨restrictText L (fun n => some (f n)), isTextFor_restrictText hfull (Set.subset_univ L)⟩
  · refine ⟨fun _ => none, ?_⟩
    ext x
    exact False.elim (hne ⟨x⟩)

/-- An informant `I` is valid for `L` iff every `x : α` appears in `I` and every label matches
membership in `L`. -/
def IsInformantFor {α : Type} (L : Set α) (I : InformantData α) : Prop :=
  (∀ x : α, ∃ n : ℕ, (I n).1 = x) ∧ (∀ n : ℕ, (I n).2 = true ↔ (I n).1 ∈ L)

/-- Every language over a nonempty countable domain `α` admits a valid informant. -/
theorem exists_informant_for_countable {α : Type} [Countable α] [Nonempty α] (L : Set α) :
    ∃ I : InformantData α, IsInformantFor L I := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat α
  refine ⟨fun n => (f n, decide (f n ∈ L)), ?_, ?_⟩
  · intro x
    exact hf x
  · intro n
    simp

/-! ## Section 3: Learners and Identification in the Limit (`TxtEx`, `InfEx`) -/

/-- An inductive-inference learner maps finite observation prefixes to hypothesis indices in `ℕ`. -/
abbrev Learner (σ : Type) := List σ → ℕ

/-- A learner `M` converges to hypothesis index `e` on stream `S` if `M` outputs `e` on all
sufficiently long prefixes of `S`. -/
def ConvergesTo {σ : Type} (M : Learner σ) (S : ℕ → σ) (e : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, M (prefixList S n) = e

/-- A text learner `M` identifies `L` in family `F` on positive text `T`. -/
def IdentifiesTextOn {α : Type} (M : Learner (Option α)) (F : LangFamily α)
    (L : Set α) (T : TextData α) : Prop :=
  ∃ e : ℕ, F e = L ∧ ConvergesTo M T e

/-- A text learner `M` identifies `L` in family `F` if it identifies `L` on every text for `L`. -/
def IdentifiesText {α : Type} (M : Learner (Option α)) (F : LangFamily α) (L : Set α) : Prop :=
  ∀ T : TextData α, IsTextFor L T → IdentifiesTextOn M F L T

/-- Gold's class `TxtEx`: `F` is identifiable in the limit from positive text alone. -/
def TxtEx {α : Type} (F : LangFamily α) : Prop :=
  ∃ M : Learner (Option α), ∀ i : ℕ, IdentifiesText M F (F i)

/-- An informant learner `M` identifies `L` in family `F` on informant `I`. -/
def IdentifiesInfOn {α : Type} (M : Learner (α × Bool)) (F : LangFamily α)
    (L : Set α) (I : InformantData α) : Prop :=
  ∃ e : ℕ, F e = L ∧ ConvergesTo M I e

/-- An informant learner `M` identifies `L` in family `F` if it identifies `L` on every informant
for `L`. -/
def IdentifiesInf {α : Type} (M : Learner (α × Bool)) (F : LangFamily α) (L : Set α) : Prop :=
  ∀ I : InformantData α, IsInformantFor L I → IdentifiesInfOn M F L I

/-- Gold's class `InfEx`: `F` is identifiable in the limit from two-sided informants. -/
def InfEx {α : Type} (F : LangFamily α) : Prop :=
  ∃ M : Learner (α × Bool), ∀ i : ℕ, IdentifiesInf M F (F i)

/-- `TxtEx` is downward closed under taking subfamilies. -/
theorem txtEx_of_subfamily {α : Type} {F G : LangFamily α}
    (hsub : F.Subfamily G) (hG : TxtEx G) : TxtEx F := by
  classical
  rcases hG with ⟨M, hM⟩
  let translate : ℕ → ℕ := fun e =>
    if h : ∃ i : ℕ, F i = G e then Nat.find h else 0
  refine ⟨fun σ => translate (M σ), fun i T hT => ?_⟩
  rcases hsub i with ⟨j, hj⟩
  have hId := hM j T (hj.symm ▸ hT)
  rcases hId with ⟨e, he, N, hN⟩
  have hex : ∃ k : ℕ, F k = G e := ⟨i, hj.symm.trans he.symm⟩
  refine ⟨translate e, ?_, N, fun n hn => by dsimp only; rw [hN n hn]⟩
  have hspec : F (Nat.find hex) = G e := Nat.find_spec hex
  have htr : translate e = Nat.find hex := by simp [translate, hex]
  rw [htr, hspec, he, hj]

/-- `InfEx` is downward closed under taking subfamilies. -/
theorem infEx_of_subfamily {α : Type} {F G : LangFamily α}
    (hsub : F.Subfamily G) (hG : InfEx G) : InfEx F := by
  classical
  rcases hG with ⟨M, hM⟩
  let translate : ℕ → ℕ := fun e =>
    if h : ∃ i : ℕ, F i = G e then Nat.find h else 0
  refine ⟨fun σ => translate (M σ), fun i I hI => ?_⟩
  rcases hsub i with ⟨j, hj⟩
  have hId := hM j I (hj.symm ▸ hI)
  rcases hId with ⟨e, he, N, hN⟩
  have hex : ∃ k : ℕ, F k = G e := ⟨i, hj.symm.trans he.symm⟩
  refine ⟨translate e, ?_, N, fun n hn => by dsimp only; rw [hN n hn]⟩
  have hspec : F (Nat.find hex) = G e := Nat.find_spec hex
  have htr : translate e = Nat.find hex := by simp [translate, hex]
  rw [htr, hspec, he, hj]

/-- Converting an informant stream into a positive text stream by replacing negative examples with
the pause symbol `none`. -/
def infToText {α : Type} (I : InformantData α) : TextData α :=
  fun n => if (I n).2 then some (I n).1 else none

/-- Converting an informant prefix into the corresponding positive text prefix. -/
def infPrefixToTextPrefix {α : Type} (σ : List (α × Bool)) : List (Option α) :=
  σ.map fun p => if p.2 then some p.1 else none

/-- `infPrefixToTextPrefix` commutes with taking prefixes of length `n`. -/
theorem infPrefixToTextPrefix_prefixList {α : Type} (I : InformantData α) (n : ℕ) :
    infPrefixToTextPrefix (prefixList I n) = prefixList (infToText I) n := by
  simp [infPrefixToTextPrefix, prefixList, infToText, List.map_map, Function.comp_def]

/-- Turning a valid informant for `L` into a text yields a valid positive text for `L`. -/
theorem isTextFor_infToText {α : Type} {L : Set α} {I : InformantData α}
    (hI : IsInformantFor L I) : IsTextFor L (infToText I) := by
  ext x
  constructor
  · rintro ⟨n, hn⟩
    unfold infToText at hn
    by_cases hb : (I n).2 = true
    · simp only [hb, ↓reduceIte, Option.some.injEq] at hn
      rw [← hn]
      exact (hI.2 n).mp hb
    · simp [hb] at hn
  · intro hx
    rcases hI.1 x with ⟨n, hn⟩
    have hb : (I n).2 = true := (hI.2 n).mpr (hn.symm ▸ hx)
    refine ⟨n, ?_⟩
    simp [infToText, hb, hn]

/-- **Informants Simulate Texts (`TxtEx ⊆ InfEx`):** Any family identifiable in the limit from
positive text alone is also identifiable in the limit from informants. -/
theorem gold67_txtex_implies_infex {α : Type} {F : LangFamily α} (h : TxtEx F) : InfEx F := by
  rcases h with ⟨M, hM⟩
  refine ⟨fun σ => M (infPrefixToTextPrefix σ), fun i I hI => ?_⟩
  rcases hM i (infToText I) (isTextFor_infToText hI) with ⟨e, he, N, hN⟩
  refine ⟨e, he, N, fun n hn => ?_⟩
  dsimp only
  rw [infPrefixToTextPrefix_prefixList]
  exact hN n hn

/-! ## Section 4: The Blum–Blum Locking Sequence Lemma -/

/-- A finite prefix `σ` is a *locking sequence* for learner `M` on language `L` in family `F` if
its content lies in `L`, `M σ` already names `L`, and no finite extension with content in `L` can
change `M`'s hypothesis. -/
def IsLockingSeq {α : Type} (M : Learner (Option α)) (F : LangFamily α)
    (L : Set α) (σ : List (Option α)) : Prop :=
  listContent σ ⊆ L ∧ F (M σ) = L ∧
    ∀ τ : List (Option α), listContent τ ⊆ L → M (σ ++ τ) = M σ

private noncomputable def lockingStep {α : Type} (M : Learner (Option α))
    (L : Set α) (T₀ : TextData α) (k : ℕ) (p : List (Option α)) : List (Option α) :=
  let p' := p ++ [T₀ k]
  by
    classical
    exact if h : ∃ τ : List (Option α), listContent τ ⊆ L ∧ M (p' ++ τ) ≠ M p' then
      p' ++ Classical.choose h
    else
      p'

private noncomputable def lockingPref {α : Type} (M : Learner (Option α))
    (L : Set α) (T₀ : TextData α) : ℕ → List (Option α)
  | 0 => []
  | k + 1 => lockingStep M L T₀ k (lockingPref M L T₀ k)

private theorem lockingStep_isPrefix {α : Type} (M : Learner (Option α))
    (L : Set α) (T₀ : TextData α) (k : ℕ) (p : List (Option α)) :
    (p ++ [T₀ k]) <+: lockingStep M L T₀ k p := by
  unfold lockingStep
  dsimp only
  split_ifs
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

private theorem lockingPref_prefix_succ {α : Type} (M : Learner (Option α))
    (L : Set α) (T₀ : TextData α) (k : ℕ) :
    lockingPref M L T₀ k <+: lockingPref M L T₀ (k + 1) := by
  exact (List.prefix_append _ _).trans (lockingStep_isPrefix M L T₀ k _)

private theorem lockingPref_prefix_le {α : Type} (M : Learner (Option α))
    (L : Set α) (T₀ : TextData α) {j k : ℕ} (h : j ≤ k) :
    lockingPref M L T₀ j <+: lockingPref M L T₀ k := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (lockingPref_prefix_succ M L T₀ _)

private theorem lockingPref_length_strictMono {α : Type} (M : Learner (Option α))
    (L : Set α) (T₀ : TextData α) (k : ℕ) :
    (lockingPref M L T₀ k).length + 1 ≤ (lockingPref M L T₀ (k + 1)).length := by
  have hp := lockingStep_isPrefix M L T₀ k (lockingPref M L T₀ k)
  have hle := hp.length_le
  simpa [lockingPref, List.length_append] using hle

private theorem lockingPref_length_ge {α : Type} (M : Learner (Option α))
    (L : Set α) (T₀ : TextData α) (k : ℕ) :
    k ≤ (lockingPref M L T₀ k).length := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hstep := lockingPref_length_strictMono M L T₀ k
      omega

private theorem lockingPref_content_subset {α : Type} (M : Learner (Option α))
    (L : Set α) {T₀ : TextData α} (hT₀ : IsTextFor L T₀) (k : ℕ) :
    listContent (lockingPref M L T₀ k) ⊆ L := by
  induction k with
  | zero => simp [lockingPref]
  | succ k ih =>
      have hsingle : listContent [T₀ k] ⊆ L := by
        intro x hx
        simp only [mem_listContent, List.mem_singleton] at hx
        rw [← hT₀]
        exact ⟨k, hx.symm⟩
      have hp' : listContent (lockingPref M L T₀ k ++ [T₀ k]) ⊆ L := by
        rw [listContent_append]
        exact Set.union_subset ih hsingle
      change listContent (lockingStep M L T₀ k (lockingPref M L T₀ k)) ⊆ L
      unfold lockingStep
      dsimp only
      split_ifs with h
      · rw [listContent_append]
        exact Set.union_subset hp' (Classical.choose_spec h).1
      · exact hp'

private theorem list_getElem_of_prefix {σ : Type} {l₁ l₂ : List σ} (hp : l₁ <+: l₂)
    {i : ℕ} (hi : i < l₁.length) :
    l₂[i]'(Nat.lt_of_lt_of_le hi hp.length_le) = l₁[i] := by
  rcases hp with ⟨t, rfl⟩
  exact List.getElem_append_left hi

/-- **Blum–Blum Locking Sequence Lemma (`gold67_locking_sequence_exists`):**
If a learner `M` identifies language `L` on every positive text for `L` (and `L` admits at least
one positive text `T₀`), then there exists a finite locking sequence `σ` for `M` on `L`. -/
theorem gold67_locking_sequence_exists {α : Type} (M : Learner (Option α)) (F : LangFamily α)
    (L : Set α) (hText : ∃ T₀ : TextData α, IsTextFor L T₀)
    (hId : IdentifiesText M F L) :
    ∃ σ : List (Option α), IsLockingSeq M F L σ := by
  classical
  by_contra hno
  rcases hText with ⟨T₀, hT₀⟩
  let P := lockingPref M L T₀
  have hlen : ∀ n : ℕ, n < (P (n + 1)).length := fun n => by
    have hge : n + 1 ≤ (P (n + 1)).length := lockingPref_length_ge M L T₀ (n + 1)
    omega
  let T : TextData α := fun n => (P (n + 1))[n]'(hlen n)
  have hT_get : ∀ (k n : ℕ) (hn : n < (P k).length), T n = (P k)[n] := by
    intro k n hn
    by_cases hle : n + 1 ≤ k
    · have hp := lockingPref_prefix_le M L T₀ hle
      exact (list_getElem_of_prefix hp (hlen n)).symm
    · have hle' : k ≤ n + 1 := by omega
      have hp := lockingPref_prefix_le M L T₀ hle'
      exact list_getElem_of_prefix hp hn
  have hT_pref : ∀ k : ℕ, prefixList T (P k).length = P k := by
    intro k
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [prefixList, List.getElem_map, List.getElem_range]
      exact hT_get k i hi2
  have hT_pref_mid : ∀ k : ℕ, prefixList T ((P k).length + 1) = P k ++ [T₀ k] := by
    intro k
    have hp : P k ++ [T₀ k] <+: P (k + 1) := lockingStep_isPrefix M L T₀ k (P k)
    apply List.ext_getElem
    · simp [List.length_append]
    · intro i hi1 hi2
      simp only [prefixList, List.getElem_map, List.getElem_range]
      have hi3 : i < (P (k + 1)).length := Nat.lt_of_lt_of_le hi2 hp.length_le
      rw [hT_get (k + 1) i hi3]
      exact list_getElem_of_prefix hp hi2
  have hT_valid : IsTextFor L T := by
    ext x
    constructor
    · rintro ⟨n, hn⟩
      apply lockingPref_content_subset M L hT₀ (n + 1)
      rw [mem_listContent, ← hn]
      exact List.getElem_mem (hlen n)
    · intro hx
      rw [← hT₀] at hx
      rcases hx with ⟨k, hk⟩
      refine ⟨(P k).length, ?_⟩
      have hmid := hT_pref_mid k
      have hidx : (P k).length < (prefixList T ((P k).length + 1)).length := by simp
      have heq : (prefixList T ((P k).length + 1))[(P k).length]'hidx =
          (P k ++ [T₀ k])[(P k).length]'(by simp) := by
        simp [hmid]
      simp only [prefixList, List.getElem_map, List.getElem_range] at heq
      rw [heq, List.getElem_append_right (le_refl _)]
      simpa using hk
  rcases hId T hT_valid with ⟨e, he, N, hN⟩
  have hlenN : N ≤ (P N).length := lockingPref_length_ge M L T₀ N
  have hmid_val : M (P N ++ [T₀ N]) = e := by
    rw [← hT_pref_mid N]
    exact hN ((P N).length + 1) (by omega)
  have hnext_val : M (P (N + 1)) = e := by
    rw [← hT_pref (N + 1)]
    have hge : N + 1 ≤ (P (N + 1)).length := lockingPref_length_ge M L T₀ (N + 1)
    exact hN (P (N + 1)).length (by omega)
  have hmid_content : listContent (P N ++ [T₀ N]) ⊆ L := by
    rw [listContent_append]
    refine Set.union_subset (lockingPref_content_subset M L hT₀ N) ?_
    intro x hx
    simp only [mem_listContent, List.mem_singleton] at hx
    rw [← hT₀]
    exact ⟨N, hx.symm⟩
  have hnot_lock : ¬ IsLockingSeq M F L (P N ++ [T₀ N]) := fun h => hno ⟨P N ++ [T₀ N], h⟩
  have hex : ∃ τ : List (Option α), listContent τ ⊆ L ∧ M ((P N ++ [T₀ N]) ++ τ) ≠ M (P N ++ [T₀ N]) := by
    by_contra hall
    push Not at hall
    apply hnot_lock
    refine ⟨hmid_content, ?_, hall⟩
    rw [hmid_val, he]
  have hPsucc : P (N + 1) = (P N ++ [T₀ N]) ++ Classical.choose hex := by
    change lockingStep M L T₀ N (P N) = _
    unfold lockingStep
    simp only [hex, ↓reduceDIte]
  have hne : M (P (N + 1)) ≠ M (P N ++ [T₀ N]) := by
    rw [hPsucc]
    exact (Classical.choose_spec hex).2
  exact hne (hnext_val.trans hmid_val.symm)

/-! ## Section 5: Basic Positive Learning Classes (`FinFamily` and `FIN`) -/

/-- A family `F` has finite range if every language in `F` already appears below some bound `K`. -/
def HasFiniteRange {α : Type} (F : LangFamily α) : Prop :=
  ∃ K : ℕ, ∀ i : ℕ, ∃ j < K, F i = F j

/-- **Finite-Range Families are `TxtEx`-Learnable (`gold67_finFamily_txtex`):**
Every family containing only finitely many distinct languages can be identified in the limit from
positive text by guessing the least index `< K` that is consistent and inclusion-minimal among
consistent candidates `< K`. -/
theorem gold67_finFamily_txtex {α : Type} {F : LangFamily α} (hfin : HasFiniteRange F) :
    TxtEx F := by
  classical
  rcases hfin with ⟨K, hK⟩
  let P : List (Option α) → ℕ → Prop := fun σ j =>
    j < K ∧ listContent σ ⊆ F j ∧ ∀ k < K, listContent σ ⊆ F k → ¬ (F k ⊂ F j)
  let M : Learner (Option α) := fun σ =>
    if h : ∃ j, P σ j then Nat.find h else 0
  refine ⟨M, fun i T hT => ?_⟩
  rcases hK i with ⟨i₀, hi₀K, hi₀eq⟩
  let bad : Finset ℕ := (Finset.range K).filter fun k => ¬ (F i ⊆ F k)
  have hbad_wit : ∀ k ∈ bad, ∃ n : ℕ, ∃ x : α, T n = some x ∧ x ∉ F k := by
    intro k hk
    have hnot : ¬ (F i ⊆ F k) := (Finset.mem_filter.mp hk).2
    rw [Set.not_subset] at hnot
    rcases hnot with ⟨x, hxFi, hxFk⟩
    rw [← hT] at hxFi
    rcases hxFi with ⟨n, hn⟩
    exact ⟨n, x, hn, hxFk⟩
  let witnessTime : ℕ → ℕ := fun k =>
    if hk : k ∈ bad then Classical.choose (hbad_wit k hk) else 0
  let N : ℕ := (bad.sup witnessTime) + 1
  have hex_i : ∃ j : ℕ, j < K ∧ F j = F i := ⟨i₀, hi₀K, hi₀eq.symm⟩
  let e : ℕ := Nat.find hex_i
  have he_lt : e < K := (Nat.find_spec hex_i).1
  have he_eq : F e = F i := (Nat.find_spec hex_i).2
  refine ⟨e, he_eq, N, fun n hn => ?_⟩
  have hcons_iff : ∀ k < K, listContent (prefixList T n) ⊆ F k ↔ F i ⊆ F k := by
    intro k hk
    constructor
    · intro hsub
      by_contra hnot
      have hkbad : k ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hnot⟩
      have hspec := Classical.choose_spec (hbad_wit k hkbad)
      rcases hspec with ⟨x, hTx, hxFk⟩
      have hlt_n : witnessTime k < n := by
        have hle_sup : witnessTime k ≤ bad.sup witnessTime := Finset.le_sup hkbad
        omega
      have hx_in : x ∈ listContent (prefixList T n) := by
        rw [mem_listContent, mem_prefixList]
        refine ⟨witnessTime k, hlt_n, ?_⟩
        simpa [witnessTime, hkbad] using hTx
      exact hxFk (hsub hx_in)
    · intro hsub
      exact (listContent_prefixList_subset hT n).trans hsub
  have hP_iff : ∀ j : ℕ, P (prefixList T n) j ↔ (j < K ∧ F j = F i) := by
    intro j
    constructor
    · rintro ⟨hjK, hjcons, hjmin⟩
      have hsub : F i ⊆ F j := (hcons_iff j hjK).mp hjcons
      refine ⟨hjK, Set.Subset.antisymm ?_ hsub⟩
      by_contra hne
      have hss : F i ⊂ F j := ⟨hsub, hne⟩
      have hecons : listContent (prefixList T n) ⊆ F e :=
        (hcons_iff e he_lt).mpr (by rw [he_eq])
      exact hjmin e he_lt hecons (by rwa [he_eq])
    · rintro ⟨hjK, hjeq⟩
      refine ⟨hjK, (hcons_iff j hjK).mpr (by rw [hjeq]), fun k hkK hkcons hss => ?_⟩
      have hsub : F i ⊆ F k := (hcons_iff k hkK).mp hkcons
      rw [hjeq] at hss
      exact hss.2 hsub
  have hexP : ∃ j, P (prefixList T n) j := ⟨e, (hP_iff e).mpr ⟨he_lt, he_eq⟩⟩
  change (if h : ∃ j, P (prefixList T n) j then Nat.find h else 0) = e
  simp only [hexP, ↓reduceDIte]
  apply le_antisymm
  · exact Nat.find_min' hexP ((hP_iff e).mpr ⟨he_lt, he_eq⟩)
  · exact Nat.find_min' hex_i ((hP_iff (Nat.find hexP)).mp (Nat.find_spec hexP))

/-- **Finite-Range Families are `InfEx`-Learnable:** Direct corollary of `gold67_finFamily_txtex`. -/
theorem gold67_finFamily_infex {α : Type} {F : LangFamily α} (hfin : HasFiniteRange F) :
    InfEx F :=
  gold67_txtex_implies_infex (gold67_finFamily_txtex hfin)

/-- Memorization learner for any family `F` of finite languages: guesses the least index matching
the exact set of elements observed so far. -/
noncomputable def memorizeLearner {α : Type} (F : LangFamily α) : Learner (Option α) :=
  fun σ => by
    classical
    exact if h : ∃ j : ℕ, F j = listContent σ then Nat.find h else 0

/-- **Every Family of Finite Languages is `TxtEx`-Learnable (`gold67_finite_langs_txtex`):**
If every language in `F` is finite, `memorizeLearner F` identifies `F` in the limit from positive
text alone. -/
theorem gold67_finite_langs_txtex {α : Type} {F : LangFamily α}
    (hfin : ∀ i : ℕ, (F i).Finite) : TxtEx F := by
  classical
  refine ⟨memorizeLearner F, fun i T hT => ?_⟩
  let S : Finset α := (hfin i).toFinset
  have hmem : ∀ x ∈ S, ∃ n : ℕ, T n = some x := by
    intro x hx
    have hxFi : x ∈ F i := (hfin i).mem_toFinset.mp hx
    rw [← hT] at hxFi
    exact hxFi
  let arrival : α → ℕ := fun x =>
    if hx : x ∈ S then Classical.choose (hmem x hx) else 0
  let N : ℕ := (S.sup arrival) + 1
  have hex : ∃ j : ℕ, F j = F i := ⟨i, rfl⟩
  let e : ℕ := Nat.find hex
  refine ⟨e, Nat.find_spec hex, N, fun n hn => ?_⟩
  have hcontent : listContent (prefixList T n) = F i := by
    apply Set.Subset.antisymm (listContent_prefixList_subset hT n)
    intro x hx
    have hxS : x ∈ S := (hfin i).mem_toFinset.mpr hx
    have hlt : arrival x < n := by
      have hle : arrival x ≤ S.sup arrival := Finset.le_sup hxS
      omega
    rw [mem_listContent, mem_prefixList]
    refine ⟨arrival x, hlt, ?_⟩
    simpa [arrival, hxS] using Classical.choose_spec (hmem x hxS)
  change (if h : ∃ j : ℕ, F j = listContent (prefixList T n) then Nat.find h else 0) = e
  simp only [hcontent, hex, ↓reduceDIte, e]

/-- Computable bitmask indexing `FIN` of all finite subsets of `ℕ`: index `i` represents the finite
set `{x : ℕ | i.testBit x = true}`. -/
def finFamilyNat : DecFamily ℕ :=
  fun i x => i.testBit x

/-- Computes the canonical bitmask encoding all natural numbers observed in a finite text prefix. -/
def bitmaskOfPrefix (σ : List (Option ℕ)) : ℕ :=
  σ.foldl (fun acc o => match o with | none => acc | some x => acc ||| (1 <<< x)) 0

/-- Computable memorization learner for `finFamilyNat` using exact bitmask accumulation. -/
def memorizeNatLearner : Learner (Option ℕ) :=
  bitmaskOfPrefix

private theorem foldl_or_testBit (σ : List (Option ℕ)) (init x : ℕ) :
    (σ.foldl (fun acc o => match o with | none => acc | some y => acc ||| (1 <<< y)) init).testBit x =
      (init.testBit x || decide (some x ∈ σ)) := by
  induction σ generalizing init with
  | nil => simp
  | cons o os ih =>
      rw [List.foldl_cons, ih]
      cases o with
      | none => simp
      | some y =>
          simp only [Nat.testBit_lor, Nat.testBit_shiftLeft, ge_iff_le, List.mem_cons,
            Option.some.injEq]
          by_cases hxy : x = y
          · subst hxy
            simp
          · have hyx : y ≠ x := Ne.symm hxy
            have hbit : (1 : ℕ).testBit (x - y) = false ∨ ¬ (y ≤ x) := by
              by_cases hle : y ≤ x
              · left
                have hpos : x - y ≠ 0 := by omega
                have hlt1 : 1 < 2 ^ (x - y) := by
                  have h1 : 1 ≤ x - y := by omega
                  calc
                    1 < 2 ^ 1 := by decide
                    _ ≤ 2 ^ (x - y) := Nat.pow_le_pow_right (by decide) h1
                exact Nat.testBit_lt_two_pow hlt1
              · right; exact hle
            rcases hbit with hbit | hnot
            · simp [hxy, hbit]
            · simp [hxy, hnot]

/-- A bit `x` is set in `bitmaskOfPrefix σ` iff `x ∈ listContent σ`. -/
theorem testBit_bitmaskOfPrefix (σ : List (Option ℕ)) (x : ℕ) :
    (bitmaskOfPrefix σ).testBit x = true ↔ x ∈ listContent σ := by
  unfold bitmaskOfPrefix
  rw [foldl_or_testBit]
  simp [mem_listContent]

/-- Every language in `finFamilyNat` is finite (bounded above by its index `i`). -/
theorem finFamilyNat_finite (i : ℕ) : (finFamilyNat.toLangFamily i).Finite := by
  refine (Set.finite_lt_nat i).subset ?_
  intro x hx
  change i.testBit x = true at hx
  change x < i
  by_contra hge
  have hle : i ≤ x := by omega
  have hlt : i < 2 ^ x := lt_of_le_of_lt hle Nat.lt_two_pow_self
  have hzero : i.testBit x = false := Nat.testBit_lt_two_pow hlt
  rw [hzero] at hx
  cases hx

/-- Every finite subset `S ⊆ ℕ` occurs in `finFamilyNat.toLangFamily` (via its bitmask). -/
theorem finFamilyNat_contains_finite {S : Set ℕ} (hS : S.Finite) :
    finFamilyNat.toLangFamily.Contains S := by
  let L : List ℕ := hS.toFinset.toList
  refine ⟨bitmaskOfPrefix (L.map some), ?_⟩
  ext x
  simp only [DecFamily.mem_toLangFamily, finFamilyNat, testBit_bitmaskOfPrefix, mem_listContent,
    List.mem_map, Option.some.injEq, exists_eq_right, L, Finset.mem_toList, Set.Finite.mem_toFinset]

/-- **Computable `TxtEx` Learning of `FIN` (`gold67_finFamilyNat_txtex`):**
The computable bitmask learner `memorizeNatLearner` identifies every language in `finFamilyNat`
from positive text alone, converging to its exact index `i`. -/
theorem gold67_finFamilyNat_txtex :
    ∀ i : ℕ, IdentifiesText memorizeNatLearner finFamilyNat.toLangFamily
      (finFamilyNat.toLangFamily i) := by
  intro i T hT
  have hfin : (finFamilyNat.toLangFamily i).Finite := finFamilyNat_finite i
  let S : Finset ℕ := hfin.toFinset
  have hmem : ∀ x ∈ S, ∃ n : ℕ, T n = some x := by
    intro x hx
    have hxFi : x ∈ finFamilyNat.toLangFamily i := hfin.mem_toFinset.mp hx
    rw [← hT] at hxFi
    exact hxFi
  classical
  let arrival : ℕ → ℕ := fun x =>
    if hx : x ∈ S then Classical.choose (hmem x hx) else 0
  let N : ℕ := (S.sup arrival) + 1
  refine ⟨i, rfl, N, fun n hn => ?_⟩
  apply Nat.eq_of_testBit_eq
  intro x
  have hiff : (memorizeNatLearner (prefixList T n)).testBit x = true ↔ i.testBit x = true := by
    rw [memorizeNatLearner, testBit_bitmaskOfPrefix]
    constructor
    · intro hx
      exact listContent_prefixList_subset hT n hx
    · intro hx
      have hxS : x ∈ S := hfin.mem_toFinset.mpr hx
      have hlt : arrival x < n := by
        have hle : arrival x ≤ S.sup arrival := Finset.le_sup hxS
        omega
      rw [mem_listContent, mem_prefixList]
      refine ⟨arrival x, hlt, ?_⟩
      simpa [arrival, hxS] using Classical.choose_spec (hmem x hxS)
  cases h1 : (memorizeNatLearner (prefixList T n)).testBit x <;>
    cases h2 : i.testBit x <;> simp_all

/-- **`FIN ∈ TxtEx` (`gold67_fin_in_txtex`):** The family `finFamilyNat` of all finite subsets of
`ℕ` is identifiable in the limit from positive text alone. -/
theorem gold67_fin_in_txtex : TxtEx finFamilyNat.toLangFamily :=
  ⟨memorizeNatLearner, gold67_finFamilyNat_txtex⟩

end PNP.Gold67InductiveInferenceCore
