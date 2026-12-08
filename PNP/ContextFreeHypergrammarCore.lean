/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Fintype.Defs
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import PNP.Greib65CFGAndLeftRecCore
import PNP.Minsky61PostTagUndecidabilityTheorem
import PNP.Wrathall76AlternatingQuantifierCore

/-!
# Context-Free Hypergrammars, `∃*` Nonemptiness in `P`, and `∀∃`/`∃∀` Undecidability

This module formalizes context-free hypergrammars (CFHGs) and their decidability and complexity
boundaries following Hadar Frenkel and Sarai Sheinvald, *"Realizable and Context-Free
Hyperlanguages"*, *GandALF 2022*, EPTCS **370**, pp. 114–130 (2022), `doi:10.4204/EPTCS.370.8`.

## Main Results

1. **CFHG Semantics (`CFHG`, `padInsert`, `wordAssignment`, `sat`, `derives`, `hyperlanguage`):**
   - Exact tuple-alphabet padding-insertion semantics for arbitrary quantifier prefixes
     `quants : Fin k → Bool` (`true` = `∃`, `false` = `∀`), matching Definitions 1, 13, and 14 of
     Frenkel–Sheinvald (2022).
   - **Exact `k = 0` Nullability vs. `k ≥ 1` Productivity Split (`exists_star_nonempty_iff_zero`,
     `exists_star_nonempty_iff_pos`, `exists_star_nonempty_split`):** When `G.k = 0`,
     `wordAssignment 0 [] = []`, so `(hyperlanguage G).Nonempty ↔ [] ∈ G.hat.language`
     (nullability, strictly stronger than productivity). When `0 < G.k` and `IsExistsStar G`,
     `(hyperlanguage G).Nonempty ↔ G.hat.language.Nonempty` (productivity).
   - **Concrete Separation Witnesses (`witness_k0_productive_not_nullable`,
     `witness_k1_productive_not_nullable`, `witness_k0_nullable_nonempty`):** Kernel-verified
     instances separating `k = 0` nullability from `k = 1` productivity.
2. **Constructive Fixpoints, Operational Table Algorithm, and `exists_star_nonempty_in_P`:**
   - Sound and complete bounded monotone productivity fixpoint `productiveSet` on `GreibCFG`
     (`mem_productiveSet_iff`, `greibCFG_lang_nonempty_iff`), paired with `nullableSet`
     (`greibCFG_nil_mem_lang_iff`) and an exact language equivalence bridge to Mathlib's
     `ContextFreeGrammar` (`greib_lang_eq_mathlib`).
   - Fixed-width binary CFHG codec `CFHGInst`, `encodeCFHG`, `decodeCFHG`
     (`decodeCFHG_wellFormed_and_bounds`, `decodeCFHG_encodeCFHG`) and an operational table-updating
     iterative fixpoint decider `decideExistsStarCounted` whose actual counted inner-loop steps
     are proved bounded by `12 * (x.length + 1) ^ 4` (`decideExistsStarCounted_correct`,
     `decideExistsStarCounted_steps_le`), establishing `exists_star_nonempty_in_P` (Theorem 15 of
     Frenkel–Sheinvald 2022).
3. **`∀∃` and `∃∀` CFHG Nonemptiness Undecidability (`forall_exists_cfhg_nonempty_undecidable`,
   `exists_forall_cfhg_nonempty_undecidable`):**
   - Exact reduction from CFG intersection nonemptiness `(L(G₁) ∩ L(G₂)).Nonempty` to BOTH
     `∀∃` and `∃∀` CFHG nonemptiness via `pairConcatCFG G₁ G₂` (`forallExistsPair_nonempty_iff`,
     `existsForallPair_nonempty_iff`).
   - Constructive valid-computation alternating-reversal reduction from Post `2`-Tag halting
     (`PNP.Minsky61PostTagUndecidabilityTheorem`) to CFG intersection nonemptiness
     (`tagHaltsFrom_iff_cfg_inter_nonempty`), yielding primitive-recursive reductions from
     halting of `Nat.Partrec.Code` to both `∀∃` and `∃∀` finite `2`-variable CFHG nonemptiness
     (`forall_exists_cfhg_nonempty_undecidable`, `exists_forall_cfhg_nonempty_undecidable`), plus
     kernel-verified witnesses on `sampleHalting2Tag` and `sampleLoop2Tag`.

## Prior Art Credit and Scope Notes

- Credits `facebookresearch/atlas-lean` (`commit 31881823`)
  `CSLibExt/Computability/Languages/ContextFreeHypergrammar.lean` for the Lean 4 syntax model
  (`CFHG`, `padInsert`, `wordAssignment`, `sat`, `derives`, `hyperlanguage`, `IsExistsStar`),
  which contains `0` theorems; this module discharges its open specification
  `WantedExt/TheoryOfComputation/ContextFreeHypergrammarWanted.lean` (`exists_star_nonempty_in_P`)
  under our explicit step-counted iterative table decider `PolyTimeDeciderWitness` (compiling the
  bit-table loop to a concrete single-tape Turing machine adds only standard polynomial
  simulation overhead).
- Strictly disjoint from graph hyperedge-replacement grammars (`formal-papers` `GraphGrammar/*`).
-/

set_option autoImplicit false

namespace PNP.ContextFreeHypergrammarCore

open PNP.Greib65CFGAndLeftRecCore
open PNP.Wrathall76AlternatingQuantifierCore
open PNP.Minsky61

/-! ## Section 1: Context-Free Hypergrammar Semantics (Frenkel–Sheinvald 2022) -/

/-- A hyperlanguage over alphabet `T` is a set of languages over `T`. -/
abbrev Hyperlanguage (T : Type*) := Set (Language T)

/-- A context-free hypergrammar (CFHG) over alphabet `T`: `k` word variables indexed by `Fin k`,
a quantifier prefix `quants : Fin k → Bool` (`true` = `∃`, `false` = `∀`), and an underlying
context-free grammar `hat` over the `k`-tuple padded alphabet `Fin k → Option T` (`none` = `#`). -/
structure CFHG (T : Type*) where
  -- Number of word variables.
  k : ℕ
  -- Quantifier prefix over the `k` variables (`true` = `∃`, `false` = `∀`).
  quants : Fin k → Bool
  -- Underlying context-free grammar over the padded tuple alphabet.
  hat : ContextFreeGrammar (Fin k → Option T)

/-- The context-free language of the underlying tuple grammar `G.hat`. -/
def hatLanguage {T : Type*} (G : CFHG T) :
    { L : Language (Fin G.k → Option T) // L.IsContextFree } :=
  ⟨G.hat.language, G.hat, rfl⟩

/-- Padding insertions of a word `w : List T`: all padded words over `Option T` that project back
to `w` when `none` (padding `#`) symbols are erased. -/
def padInsert {T : Type*} (w : List T) : Set (List (Option T)) :=
  { wP | wP.filterMap id = w }

/-- Every word `w` embeds into `padInsert w` via `List.map some`. -/
theorem map_some_mem_padInsert {T : Type*} (w : List T) :
    w.map some ∈ padInsert w := by
  simp [padInsert, List.filterMap_map]

/-- Appending trailing `none` padding preserves membership in `padInsert w`. -/
theorem append_replicate_none_mem_padInsert {T : Type*} {w : List T} {wP : List (Option T)}
    (hwP : wP ∈ padInsert w) (n : ℕ) :
    wP ++ List.replicate n none ∈ padInsert w := by
  simp only [padInsert, Set.mem_ofPred_eq, List.filterMap_append] at hwP ⊢
  have hrep : (List.replicate n (none : Option T)).filterMap id = [] := by
    induction n with
    | zero => rfl
    | succ m ih => simp
  rw [hrep, List.append_nil]
  exact hwP

/-- Prepending leading `none` padding preserves membership in `padInsert w`. -/
theorem prepend_replicate_none_mem_padInsert {T : Type*} {w : List T} {wP : List (Option T)}
    (hwP : wP ∈ padInsert w) (n : ℕ) :
    List.replicate n none ++ wP ∈ padInsert w := by
  simp only [padInsert, Set.mem_ofPred_eq, List.filterMap_append] at hwP ⊢
  have hrep : (List.replicate n (none : Option T)).filterMap id = [] := by
    induction n with
    | zero => rfl
    | succ m ih => simp
  rw [hrep, List.nil_append]
  exact hwP

/-- The tuple-word assignment formed from a list of padded rows `u : List (List (Option T))`:
its length is the maximum row length (`0` if `u` is empty), and position `i` assigns to variable
`j : Fin k` the `i`-th symbol of row `j` (or `none` if out of range). -/
def wordAssignment {T : Type*} (k : ℕ) (u : List (List (Option T))) :
    List (Fin k → Option T) :=
  let m := ((u.map List.length).max?.getD 0)
  (List.range m).map fun i =>
    fun j : Fin k => ((u[j.val]?.getD [])[i]?.getD none)

/-- For `k = 0` and empty row list `[]`, `wordAssignment 0 []` is the empty tuple word `[]`. -/
@[simp] theorem wordAssignment_zero_nil {T : Type*} :
    wordAssignment (T := T) 0 [] = [] := rfl

/-- Projecting a tuple word `z : List (Fin k → Option T)` onto coordinate `j : Fin k` yields its
`j`-th padded row. -/
def projectRow {T : Type*} {k : ℕ} (z : List (Fin k → Option T)) (j : Fin k) :
    List (Option T) :=
  z.map fun t => t j

/-- The list of all `k` projected padded rows of a tuple word `z`. -/
def projectRows {T : Type*} {k : ℕ} (z : List (Fin k → Option T)) :
    List (List (Option T)) :=
  List.ofFn (projectRow z)

/-- Each projected row of `z` has length `z.length`. -/
@[simp] theorem projectRow_length {T : Type*} {k : ℕ} (z : List (Fin k → Option T)) (j : Fin k) :
    (projectRow z j).length = z.length := by
  simp [projectRow]

/-- Helper: the maximum of a nonempty replicate list `List.replicate k m` is `some m`. -/
private theorem max?_replicate {k m : ℕ} (hk : 0 < k) :
    (List.replicate k m).max? = some m := by
  cases k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ k' =>
    rw [List.replicate_succ, List.max?_cons']
    congr 1
    induction k' with
    | zero => rfl
    | succ r ih => simp [List.replicate_succ, ih]

/-- Exact reconstruction theorem: for `k ≥ 1`, `wordAssignment k (projectRows z) = z`. -/
theorem wordAssignment_projectRows {T : Type*} {k : ℕ} (hk : 0 < k)
    (z : List (Fin k → Option T)) :
    wordAssignment k (projectRows z) = z := by
  unfold wordAssignment projectRows
  have hmap : (List.ofFn (projectRow z)).map List.length = List.replicate k z.length := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [projectRow]
  rw [hmap, max?_replicate hk, Option.getD_some]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_range]
    funext j
    have hj : j.val < (List.ofFn (projectRow z)).length := by simp [j.isLt]
    simp only [List.getElem?_eq_getElem hj, Option.getD_some, List.getElem_ofFn]
    have hi' : i < (projectRow z j).length := by simpa using hi₂
    rw [List.getElem?_eq_getElem hi']
    simp [projectRow]

/-- Quantifier-prefix satisfaction `L ⊢_u (qs, Ĝ)` for CFHG `G` on language `L`. -/
def sat {T : Type*} (G : CFHG T) (L : Language T) :
    List Bool → List (List (Option T)) → Prop
  | [], u => wordAssignment G.k u ∈ (hatLanguage G).val
  | true :: qs, u => ∃ w ∈ L, ∃ wP ∈ padInsert w, sat G L qs (u ++ [wP])
  | false :: qs, u => ∀ w ∈ L, ∃ wP ∈ padInsert w, sat G L qs (u ++ [wP])

/-- `G` derives a language `L` iff `L` satisfies the full quantifier prefix under the empty
assignment. -/
def derives {T : Type*} (G : CFHG T) (L : Language T) : Prop :=
  sat G L (List.ofFn G.quants) []

/-- The hyperlanguage of `G`: the set of nonempty languages derived by `G`. -/
def hyperlanguage {T : Type*} (G : CFHG T) : Hyperlanguage T :=
  { L | L.Nonempty ∧ derives G L }

/-- `G` is an `∃*`-hypergrammar iff every quantifier in `G.quants` is existential (`true`). -/
def IsExistsStar {T : Type*} (G : CFHG T) : Prop :=
  ∀ i, G.quants i = true

/-- Helper: unfolding `sat` across an all-`true` quantifier prefix of length `m` yields an
existential choice of `m` padded words from `L`. -/
theorem sat_replicate_true_iff {T : Type*} (G : CFHG T) (L : Language T) :
    ∀ (m : ℕ) (u : List (List (Option T))),
      sat G L (List.replicate m true) u ↔
        ∃ rows : List (List (Option T)),
          rows.length = m ∧
          (∀ wP ∈ rows, wP.filterMap id ∈ L) ∧
          wordAssignment G.k (u ++ rows) ∈ G.hat.language := by
  intro m
  induction m with
  | zero =>
    intro u
    simp only [List.replicate_zero, sat, hatLanguage]
    constructor
    · intro h
      refine ⟨[], rfl, fun _ hw => False.elim (List.not_mem_nil hw), ?_⟩
      simpa using h
    · rintro ⟨rows, hlen, _, hmem⟩
      cases rows with
      | nil => simpa using hmem
      | cons _ _ => simp at hlen
  | succ m ih =>
    intro u
    simp only [List.replicate_succ, sat, ih]
    constructor
    · rintro ⟨w, hwL, wP, hwP, rows, hlen, hrows, hmem⟩
      refine ⟨wP :: rows, by simp [hlen], ?_, ?_⟩
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · simpa [padInsert] using (hwP ▸ hwL)
        · exact hrows r hr'
      · simpa [List.append_assoc] using hmem
    · rintro ⟨rows, hlen, hrows, hmem⟩
      cases rows with
      | nil => simp at hlen
      | cons wP rest =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine ⟨wP.filterMap id, hrows wP (List.mem_cons_self ..), wP, rfl, rest, hlen,
          fun r hr => hrows r (List.mem_cons_of_mem _ hr), ?_⟩
        simpa [List.append_assoc] using hmem

/-- **Exact `k = 0` Characterization (Nullability):**
When `G.k = 0`, `G` is vacuously `∃*`, and `(hyperlanguage G).Nonempty` holds if and only if
`[] ∈ G.hat.language` (nullability of `G.hat`, strictly stronger than productivity). -/
theorem exists_star_nonempty_iff_zero {T : Type*} (G : CFHG T) (hk : G.k = 0) :
    (hyperlanguage G).Nonempty ↔ [] ∈ G.hat.language := by
  have hof : List.ofFn G.quants = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [hk]
  constructor
  · rintro ⟨L, _, hder⟩
    unfold derives at hder
    rw [hof] at hder
    simpa [sat, hatLanguage, wordAssignment] using hder
  · intro hnil
    refine ⟨{[]}, ⟨[], rfl⟩, ?_⟩
    unfold derives
    rw [hof]
    simpa [sat, hatLanguage, wordAssignment] using hnil

/-- **Exact `k ≥ 1` Characterization (Productivity):**
When `0 < G.k` and `G` is `∃*`, `(hyperlanguage G).Nonempty` holds if and only if
`G.hat.language.Nonempty` (productivity of the underlying CFG `G.hat`). -/
theorem exists_star_nonempty_iff_pos {T : Type*} (G : CFHG T) (hk : 0 < G.k)
    (hEx : IsExistsStar G) :
    (hyperlanguage G).Nonempty ↔ G.hat.language.Nonempty := by
  have hof : List.ofFn G.quants = List.replicate G.k true := by
    apply List.ext_getElem
    · simp
    · intro i hi₁ hi₂
      simp [hEx ⟨i, by simpa using hi₁⟩]
  constructor
  · rintro ⟨L, _, hder⟩
    unfold derives at hder
    rw [hof, sat_replicate_true_iff] at hder
    rcases hder with ⟨rows, _, _, hmem⟩
    exact ⟨wordAssignment G.k ([] ++ rows), hmem⟩
  · rintro ⟨z, hz⟩
    let rows := projectRows z
    let L : Language T := { w | ∃ r ∈ rows, r.filterMap id = w }
    have hLne : L.Nonempty := by
      let r0 := projectRow z ⟨0, hk⟩
      have hr0 : r0 ∈ rows := by
        simp only [rows, projectRows, List.mem_ofFn]
        exact ⟨⟨0, hk⟩, rfl⟩
      exact ⟨r0.filterMap id, r0, hr0, rfl⟩
    refine ⟨L, hLne, ?_⟩
    unfold derives
    rw [hof, sat_replicate_true_iff]
    refine ⟨rows, by simp [rows, projectRows], ?_, ?_⟩
    · intro r hr
      exact ⟨r, hr, rfl⟩
    · rw [List.nil_append, wordAssignment_projectRows hk z]
      exact hz

/-- **Unified Frenkel–Sheinvald `∃*` Nonemptiness Split (`k = 0` Nullability vs. `k ≥ 1`
Productivity):** For every `∃*` CFHG `G`, `(hyperlanguage G).Nonempty` holds iff:
- when `G.k = 0`: `[] ∈ G.hat.language` (nullability),
- when `0 < G.k`: `G.hat.language.Nonempty` (productivity). -/
theorem exists_star_nonempty_split {T : Type*} (G : CFHG T) (hEx : IsExistsStar G) :
    (hyperlanguage G).Nonempty ↔
      if G.k = 0 then [] ∈ G.hat.language else G.hat.language.Nonempty := by
  split_ifs with hk
  · exact exists_star_nonempty_iff_zero G hk
  · exact exists_star_nonempty_iff_pos G (Nat.pos_of_ne_zero hk) hEx

/-! ## Section 2: Concrete Separation Witnesses for the `k = 0` vs. `k ≥ 1` Split -/

/-- A `k = 0` CFHG whose underlying grammar derives only the length-`1` word `[Fin.elim0]`, so
`G.hat.language` is nonempty (productive) yet `[] ∉ G.hat.language` (not nullable), and therefore
`hyperlanguage G = ∅`. -/
def k0NonNullableCFHG : CFHG Bool where
  k := 0
  quants := Fin.elim0
  hat :=
    { NT := Unit
      initial := ()
      rules := {⟨(), [Symbol.terminal Fin.elim0]⟩} }

/-- A `k = 0` CFHG whose underlying grammar derives `[]`, so its hyperlanguage is nonempty. -/
def k0NullableCFHG : CFHG Bool where
  k := 0
  quants := Fin.elim0
  hat :=
    { NT := Unit
      initial := ()
      rules := {⟨(), []⟩} }

/-- A `k = 1` `∃*` CFHG whose underlying grammar derives only the length-`1` word
`[fun _ => some true]`, so `[] ∉ G.hat.language` (not nullable) yet `hyperlanguage G` is
nonempty (witnessed by `{[true]}`). -/
def k1NonNullableCFHG : CFHG Bool where
  k := 1
  quants := fun _ => true
  hat :=
    { NT := Unit
      initial := ()
      rules := {⟨(), [Symbol.terminal (fun _ => some true)]⟩} }

/-- Helper: constructing `ContextFreeRule.Rewrites r (p ++ [nonterminal r.input] ++ s) (p ++ r.output ++ s)`. -/
private theorem rewrites_append {T N : Type} {r : ContextFreeRule T N}
    (p s : List (Symbol T N)) :
    r.Rewrites (p ++ [Symbol.nonterminal r.input] ++ s) (p ++ r.output ++ s) := by
  induction p with
  | nil =>
    simpa using ContextFreeRule.Rewrites.head (r := r) s
  | cons x p ih =>
    simpa using ContextFreeRule.Rewrites.cons x ih

/-- Helper: decomposing `r.Rewrites u v` into prefix `p` and suffix `s`. -/
private theorem rewrites_exists_append {T N : Type} {r : ContextFreeRule T N}
    {u v : List (Symbol T N)} (h : r.Rewrites u v) :
    ∃ p s : List (Symbol T N),
      u = p ++ [Symbol.nonterminal r.input] ++ s ∧ v = p ++ r.output ++ s := by
  induction h with
  | head s => exact ⟨[], s, rfl, rfl⟩
  | cons x _ ih =>
    obtain ⟨p, s, rfl, rfl⟩ := ih
    exact ⟨x :: p, s, by simp, by simp⟩

/-- Witness 1: `k0NonNullableCFHG` has nonempty `hat.language`, is `∃*`, yet its hyperlanguage is
empty because `k = 0` requires nullability (`[] ∈ hat.language`). -/
theorem witness_k0_productive_not_nullable :
    IsExistsStar k0NonNullableCFHG ∧
    k0NonNullableCFHG.hat.language.Nonempty ∧
    ¬ (hyperlanguage k0NonNullableCFHG).Nonempty := by
  refine ⟨fun i => i.elim0, ?_, ?_⟩
  · refine ⟨[Fin.elim0], ?_⟩
    let r0 : ContextFreeRule (Fin k0NonNullableCFHG.k → Option Bool) k0NonNullableCFHG.hat.NT :=
      ⟨(), [Symbol.terminal Fin.elim0]⟩
    have hr : r0 ∈ k0NonNullableCFHG.hat.rules := Finset.mem_singleton_self r0
    have hrw := ContextFreeRule.Rewrites.head (r := r0) []
    rw [List.append_nil] at hrw
    exact Relation.ReflTransGen.single ⟨r0, hr, hrw⟩
  · rw [exists_star_nonempty_iff_zero k0NonNullableCFHG rfl]
    intro hnil
    have hstep : ∀ u v, k0NonNullableCFHG.hat.Produces u v → u.length ≤ v.length := by
      intro u v hp
      rcases hp with ⟨r, hr, hrw⟩
      have hrEq : r = ⟨(), [Symbol.terminal Fin.elim0]⟩ := Finset.mem_singleton.mp hr
      obtain ⟨p, s, hu, hv⟩ := rewrites_exists_append hrw
      rw [hu, hv, hrEq]
      simp
    have hlen : ∀ u v, k0NonNullableCFHG.hat.Derives u v → u.length ≤ v.length := by
      intro u v hd
      induction hd with
      | refl => exact Nat.le_refl _
      | tail _ hstep' ih => exact Nat.le_trans ih (hstep _ _ hstep')
    have hle := hlen _ _ hnil
    simp at hle

/-- Witness 2: `k1NonNullableCFHG` is `∃*`, is NOT nullable (`[] ∉ hat.language`), yet its
hyperlanguage is nonempty because `k = 1 ≥ 1` only requires productivity. -/
theorem witness_k1_productive_not_nullable :
    IsExistsStar k1NonNullableCFHG ∧
    [] ∉ k1NonNullableCFHG.hat.language ∧
    (hyperlanguage k1NonNullableCFHG).Nonempty := by
  refine ⟨fun _ => rfl, ?_, ?_⟩
  · intro hnil
    have hstep : ∀ u v, k1NonNullableCFHG.hat.Produces u v → u.length ≤ v.length := by
      intro u v hp
      rcases hp with ⟨r, hr, hrw⟩
      have hrEq : r = ⟨(), [Symbol.terminal (fun _ => some true)]⟩ := Finset.mem_singleton.mp hr
      obtain ⟨p, s, hu, hv⟩ := rewrites_exists_append hrw
      rw [hu, hv, hrEq]
      simp
    have hlen : ∀ u v, k1NonNullableCFHG.hat.Derives u v → u.length ≤ v.length := by
      intro u v hd
      induction hd with
      | refl => exact Nat.le_refl _
      | tail _ hstep' ih => exact Nat.le_trans ih (hstep _ _ hstep')
    have hle := hlen _ _ hnil
    simp at hle
  · rw [exists_star_nonempty_iff_pos k1NonNullableCFHG Nat.zero_lt_one (fun _ => rfl)]
    refine ⟨[fun _ => some true], ?_⟩
    let r1 : ContextFreeRule (Fin k1NonNullableCFHG.k → Option Bool) k1NonNullableCFHG.hat.NT :=
      ⟨(), [Symbol.terminal (fun _ => some true)]⟩
    have hr : r1 ∈ k1NonNullableCFHG.hat.rules := Finset.mem_singleton_self r1
    have hrw := ContextFreeRule.Rewrites.head (r := r1) []
    rw [List.append_nil] at hrw
    exact Relation.ReflTransGen.single ⟨r1, hr, hrw⟩

/-- Witness 3: `k0NullableCFHG` is `k = 0` and nullable, so its hyperlanguage is nonempty. -/
theorem witness_k0_nullable_nonempty :
    IsExistsStar k0NullableCFHG ∧ (hyperlanguage k0NullableCFHG).Nonempty := by
  refine ⟨fun i => i.elim0, ?_⟩
  rw [exists_star_nonempty_iff_zero k0NullableCFHG rfl]
  let r0 : ContextFreeRule (Fin k0NullableCFHG.k → Option Bool) k0NullableCFHG.hat.NT := ⟨(), []⟩
  have hr : r0 ∈ k0NullableCFHG.hat.rules := Finset.mem_singleton_self r0
  have hrw := ContextFreeRule.Rewrites.head (r := r0) []
  rw [List.append_nil] at hrw
  exact Relation.ReflTransGen.single ⟨r0, hr, hrw⟩

/-! ## Section 3: Exact Productivity Fixpoint on `GreibCFG` and Mathlib `ContextFreeGrammar` Bridge -/

/-- One monotone step of productive nonterminal discovery for a `GreibCFG`: all `r.lhs` whose
RHS contains only terminals or nonterminals already in `S`. -/
def productiveStep {N T : Type} [DecidableEq N] (G : GreibCFG N T) (S : List N) : List N :=
  (G.rules.filter fun r =>
    r.rhs.all fun s =>
      match s with
      | Sym.tm _ => true
      | Sym.nt B => decide (B ∈ S)).map Rule.lhs

/-- The exact list of productive (generating) nonterminals of `G`, computed by `|allNTs G|`
monotone closure iterations. -/
def productiveSet {N T : Type} [DecidableEq N] (G : GreibCFG N T) : List N :=
  iterClosure (productiveStep G) (allNTs G).length []

/-- Boolean predicate testing productivity of a nonterminal `A` in `G`. -/
def isProductive {N T : Type} [DecidableEq N] (G : GreibCFG N T) (A : N) : Bool :=
  decide (A ∈ productiveSet G)

/-- Soundness of `productiveStep`: if every symbol in `S` derives some terminal word, so does
every symbol in `productiveStep G S`. -/
theorem productiveStep_sound {N T : Type} [DecidableEq N] {G : GreibCFG N T} {S : List N}
    (hS : ∀ B ∈ S, ∃ w, Yields G [Sym.nt B] w) {A : N} (hA : A ∈ productiveStep G S) :
    ∃ w, Yields G [Sym.nt A] w := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hA
  obtain ⟨hr_mem, hall⟩ := List.mem_filter.mp hr
  have hrhs : ∀ (γ : List (Sym N T)),
      (∀ s ∈ γ, match s with | Sym.tm _ => True | Sym.nt B => B ∈ S) →
      ∃ w, Yields G γ w := by
    intro γ
    induction γ with
    | nil => intro _; exact ⟨[], 0, .nil⟩
    | cons s γ ih =>
      intro hγ
      have hs := hγ s (List.mem_cons_self ..)
      obtain ⟨w₂, k₂, hk₂⟩ := ih (fun x hx => hγ x (List.mem_cons_of_mem _ hx))
      cases s with
      | tm a => exact ⟨a :: w₂, k₂, .cons_tm a hk₂⟩
      | nt B =>
        obtain ⟨w₁, k₁, hk₁⟩ := hS B hs
        exact ⟨w₁ ++ w₂, k₁ + k₂,
          (yieldsN_append_iff (α := [Sym.nt B]) (β := γ)).mpr
            ⟨k₁, k₂, w₁, w₂, rfl, rfl, hk₁, hk₂⟩⟩
  have hcond : ∀ s ∈ r.rhs, match s with | Sym.tm _ => True | Sym.nt B => B ∈ S := by
    intro s hs
    have hb := List.all_eq_true.mp hall s hs
    cases s with
    | tm _ => trivial
    | nt B => exact of_decide_eq_true hb
  obtain ⟨w, k, hk⟩ := hrhs r.rhs hcond
  refine ⟨w, k + 0 + 1, ?_⟩
  simpa using YieldsN.cons_nt hr_mem hk .nil

/-- Soundness of `productiveSet G`: every `A ∈ productiveSet G` derives some terminal word. -/
theorem productiveSet_sound {N T : Type} [DecidableEq N] {G : GreibCFG N T}
    {A : N} (hA : A ∈ productiveSet G) : ∃ w, Yields G [Sym.nt A] w := by
  have haux : ∀ n acc, (∀ B ∈ acc, ∃ w, Yields G [Sym.nt B] w) →
      ∀ B ∈ iterClosure (productiveStep G) n acc, ∃ w, Yields G [Sym.nt B] w := by
    intro n
    induction n with
    | zero =>
      intro acc hacc B hB
      exact hacc B (List.mem_dedup.mp hB)
    | succ n ih =>
      intro acc hacc B hB
      apply ih _ _ B hB
      intro C hC
      rcases List.mem_append.mp (List.mem_dedup.mp hC) with h1 | h2
      · exact hacc C (List.mem_dedup.mp h1)
      · exact productiveStep_sound (fun D hD => hacc D (List.mem_dedup.mp hD)) h2
  exact haux (allNTs G).length [] (fun _ h => by cases h) A hA

/-- Closure of `productiveSet G`: if `r ∈ G.rules` and every nonterminal in `r.rhs` is in
`productiveSet G`, then `r.lhs ∈ productiveSet G`. -/
theorem productiveSet_closed {N T : Type} [DecidableEq N] {G : GreibCFG N T}
    {r : Rule N T} (hr : r ∈ G.rules)
    (hrhs : ∀ s ∈ r.rhs, match s with | Sym.tm _ => True | Sym.nt B => B ∈ productiveSet G) :
    r.lhs ∈ productiveSet G := by
  have hmono : ∀ s₁ s₂ : List N, (∀ x ∈ s₁, x ∈ s₂) →
      ∀ y ∈ productiveStep G s₁, y ∈ productiveStep G s₂ := by
    intro s₁ s₂ hsub' y hy
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hy
    obtain ⟨hrG, hall⟩ := List.mem_filter.mp hr'
    refine List.mem_map.mpr ⟨r', List.mem_filter.mpr ⟨hrG, List.all_eq_true.mpr ?_⟩, rfl⟩
    intro s hs
    have hsb := List.all_eq_true.mp hall s hs
    cases s with
    | tm _ => rfl
    | nt B => exact decide_eq_true (hsub' B (of_decide_eq_true hsb))
  have hsub : ∀ S : List N, (∀ B ∈ S, B ∈ allNTs G) →
      ∀ B ∈ productiveStep G S, B ∈ allNTs G := by
    intro S _ B hB
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hB
    exact lhs_mem_allNTs (List.mem_filter.mp hr').1
  have hfix := iterClosure_fixed (productiveStep G) (allNTs G) hmono hsub
    (allNTs G).length [] (fun _ h => by cases h) (by simp)
  apply hfix
  refine List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, List.all_eq_true.mpr ?_⟩, rfl⟩
  intro s hs
  cases s with
  | tm _ => rfl
  | nt B => exact decide_eq_true (hrhs (Sym.nt B) hs)

/-- Completeness of `productiveSet G`: if `YieldsN G k γ w`, then every nonterminal in `γ`
belongs to `productiveSet G`. -/
theorem yieldsN_all_productive {N T : Type} [DecidableEq N] {G : GreibCFG N T} :
    ∀ {k : ℕ} {γ : List (Sym N T)} {w : List T},
      YieldsN G k γ w →
      ∀ s ∈ γ, match s with | Sym.tm _ => True | Sym.nt B => B ∈ productiveSet G
  | _, _, _, .nil, _, hs => by cases hs
  | _, _, _, .cons_tm _ h, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hs'
    · trivial
    · exact yieldsN_all_productive h s hs'
  | _, _, _, .cons_nt hr h₁ h₂, s, hs => by
    rcases List.mem_cons.mp hs with rfl | hs'
    · exact productiveSet_closed hr (yieldsN_all_productive h₁)
    · exact yieldsN_all_productive h₂ s hs'

/-- Exact characterization of `productiveSet G`: `A ∈ productiveSet G ↔ ∃ w, Yields G [Sym.nt A] w`. -/
theorem mem_productiveSet_iff {N T : Type} [DecidableEq N] {G : GreibCFG N T} {A : N} :
    A ∈ productiveSet G ↔ ∃ w, Yields G [Sym.nt A] w := by
  constructor
  · exact productiveSet_sound
  · rintro ⟨w, k, hk⟩
    exact yieldsN_all_productive hk (Sym.nt A) (List.mem_cons_self ..)

/-- Exact nonemptiness characterization for `GreibCFG`:
`(lang G).Nonempty ↔ G.start ∈ productiveSet G`. -/
theorem greibCFG_lang_nonempty_iff {N T : Type} [DecidableEq N] (G : GreibCFG N T) :
    (lang G).Nonempty ↔ G.start ∈ productiveSet G := by
  constructor
  · rintro ⟨w, hw⟩
    exact mem_productiveSet_iff.mpr ⟨w, mem_lang_iff_yields.mp hw⟩
  · intro h
    obtain ⟨w, hw⟩ := mem_productiveSet_iff.mp h
    exact ⟨w, mem_lang_iff_yields.mpr hw⟩

/-- Exact nullability characterization for `GreibCFG`:
`[] ∈ lang G ↔ G.start ∈ nullableSet G`. -/
theorem greibCFG_nil_mem_lang_iff {N T : Type} [DecidableEq N] (G : GreibCFG N T) :
    [] ∈ lang G ↔ G.start ∈ nullableSet G := by
  rw [mem_lang_iff_yields, ← mem_nullableSet_iff]

/-- Translates a `Greib65` symbol into a Mathlib `Symbol`. -/
def symToMathlib {N T : Type} : Sym N T → Symbol T N
  | Sym.nt A => Symbol.nonterminal A
  | Sym.tm a => Symbol.terminal a

/-- Translates a `Greib65` rule into a Mathlib `ContextFreeRule`. -/
def ruleToMathlib {N T : Type} (r : Rule N T) : ContextFreeRule T N :=
  ⟨r.lhs, r.rhs.map symToMathlib⟩

/-- Translates a finite `GreibCFG N T` into a Mathlib `ContextFreeGrammar T`. -/
@[reducible] def greibToMathlib {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    ContextFreeGrammar T where
  NT := N
  initial := G.start
  rules := (G.rules.map ruleToMathlib).toFinset

/-- Helper: inverting a Mathlib `ContextFreeRule.Rewrites` step on `u.map symToMathlib`. -/
private theorem inv_mathlib_step {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) {u : List (Sym N T)} {v' : List (Symbol T N)}
    (hp : (greibToMathlib G).Produces (u.map symToMathlib) v') :
    ∃ v : List (Sym N T), v' = v.map symToMathlib ∧ Step G u v := by
  have hinj : Function.Injective (symToMathlib (N := N) (T := T)) := by
    intro s₁ s₂ h
    cases s₁ <;> cases s₂ <;> simp [symToMathlib] at h <;> subst h <;> rfl
  rcases hp with ⟨r', hr', hrw⟩
  rcases List.mem_map.mp (List.mem_toFinset.mp hr') with ⟨r, hr, rfl⟩
  have hrw' : (ruleToMathlib r).Rewrites (u.map symToMathlib) v' := hrw
  obtain ⟨p', s', h1, h2⟩ := rewrites_exists_append hrw'
  have hu_eq : u.map symToMathlib = p' ++ [Symbol.nonterminal r.lhs] ++ s' := h1
  have hv_eq : v' = p' ++ r.rhs.map symToMathlib ++ s' := h2
  let p := u.take p'.length
  let s := u.drop (p'.length + 1)
  have hp' : p.map symToMathlib = p' := by
    have h := congrArg (List.take p'.length) hu_eq
    rw [← List.map_take, List.append_assoc, List.take_left] at h
    exact h
  have hlen_p : p'.length < u.length := by
    have h := congrArg List.length hu_eq
    simp only [List.length_map, List.length_append, List.length_singleton] at h
    omega
  have hs' : s.map symToMathlib = s' := by
    have h := congrArg (List.drop (p'.length + 1)) hu_eq
    rw [← List.map_drop] at h
    have hdrop : (p' ++ [Symbol.nonterminal r.lhs] ++ s').drop (p'.length + 1) = s' := by
      have hl : (p' ++ [Symbol.nonterminal r.lhs]).length = p'.length + 1 := by simp
      rw [← hl, List.drop_left]
    rw [hdrop] at h
    exact h
  have hmid : u[p'.length] = Sym.nt r.lhs := by
    apply hinj
    have hget := congrArg (fun l => l[p'.length]?) hu_eq
    simp only [List.getElem?_map, List.getElem?_eq_getElem hlen_p, Option.map_some] at hget
    have hrhs_get : (p' ++ [Symbol.nonterminal r.lhs] ++ s')[p'.length]? =
        some (Symbol.nonterminal r.lhs) := by
      rw [List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp
    rw [hrhs_get, Option.some.injEq] at hget
    exact hget
  have hu_decomp : u = p ++ Sym.nt r.lhs :: s := by
    have h1' : u = u.take p'.length ++ u.drop p'.length := (List.take_append_drop _ _).symm
    have h2' : u.drop p'.length = u[p'.length] :: u.drop (p'.length + 1) :=
      List.drop_eq_getElem_cons hlen_p
    rw [h1', h2', hmid]
  refine ⟨p ++ r.rhs ++ s, ?_, p, s, r, hr, hu_decomp, rfl⟩
  rw [hv_eq, List.map_append, List.map_append, hp', hs']

/-- Single-step equivalence between `GreibCFG.Step` and Mathlib `ContextFreeGrammar.Produces`. -/
theorem step_iff_mathlib_produces {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) (u v : List (Sym N T)) :
    Step G u v ↔ (greibToMathlib G).Produces (u.map symToMathlib) (v.map symToMathlib) := by
  have hinj : Function.Injective (symToMathlib (N := N) (T := T)) := by
    intro s₁ s₂ h
    cases s₁ <;> cases s₂ <;> simp [symToMathlib] at h <;> subst h <;> rfl
  constructor
  · rintro ⟨p, s, r, hr, rfl, rfl⟩
    refine ⟨ruleToMathlib r, ?_, ?_⟩
    · change ruleToMathlib r ∈ (G.rules.map ruleToMathlib).toFinset
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨r, hr, rfl⟩)
    · change (ruleToMathlib r).Rewrites _ _
      have hrw := rewrites_append (r := ruleToMathlib r) (p.map symToMathlib) (s.map symToMathlib)
      rw [List.map_append, List.map_cons, List.map_append, List.map_append]
      simpa [ruleToMathlib, symToMathlib, List.append_assoc] using hrw
  · intro hp
    obtain ⟨v₀, hv₀, hst⟩ := inv_mathlib_step G hp
    have heq : v = v₀ := List.map_injective_iff.mpr hinj hv₀
    subst heq
    exact hst

/-- Multi-step equivalence between `GreibCFG.Derives` and Mathlib `ContextFreeGrammar.Derives`. -/
theorem derives_iff_mathlib_derives {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) (u v : List (Sym N T)) :
    Derives G u v ↔ (greibToMathlib G).Derives (u.map symToMathlib) (v.map symToMathlib) := by
  have hinj : Function.Injective (symToMathlib (N := N) (T := T)) := by
    intro s₁ s₂ h
    cases s₁ <;> cases s₂ <;> simp [symToMathlib] at h <;> subst h <;> rfl
  constructor
  · rintro ⟨n, hn⟩
    induction hn with
    | zero _ => exact Relation.ReflTransGen.refl
    | step hst _ ih =>
      exact Relation.ReflTransGen.head ((step_iff_mathlib_produces G _ _).mp hst) ih
  · intro hd
    have haux : ∀ w₁ w₂ : List (Symbol T N), (greibToMathlib G).Derives w₁ w₂ →
        ∀ u₁ : List (Sym N T), w₁ = u₁.map symToMathlib →
          ∃ u₂ : List (Sym N T), w₂ = u₂.map symToMathlib ∧ Derives G u₁ u₂ := by
      intro w₁ w₂ h
      induction h with
      | refl => intro u₁ hu; exact ⟨u₁, hu, 0, .zero _⟩
      | tail _ hprod ih =>
        intro u₁ hu
        obtain ⟨u₂, hu₂, n, hn⟩ := ih u₁ hu
        rw [hu₂] at hprod
        obtain ⟨u₃, hu₃, hst⟩ := inv_mathlib_step G hprod
        have htrans : ∀ {a b c : List (Sym N T)} {m₁ m₂ : ℕ},
            DerivesN G m₁ a b → DerivesN G m₂ b c → DerivesN G (m₁ + m₂) a c := by
          intro a b c m₁ m₂ d₁ d₂
          induction d₁ with
          | zero _ => simpa using d₂
          | step hs _ ihd =>
            rw [Nat.succ_add]
            exact .step hs (ihd d₂)
        exact ⟨u₃, hu₃, n + 1, htrans hn (.step hst (.zero _))⟩
    obtain ⟨u₂, hu₂, hder⟩ := haux _ _ hd u rfl
    have heq : u₂ = v := List.map_injective_iff.mpr hinj hu₂.symm
    subst heq
    exact hder

/-- Exact language equality between `GreibCFG.lang` and Mathlib `(greibToMathlib G).language`. -/
theorem greib_lang_eq_mathlib {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    lang G = (greibToMathlib G).language := by
  ext w
  rw [mem_lang_iff_derives]
  have h := derives_iff_mathlib_derives G [Sym.nt G.start] (w.map Sym.tm)
  simpa [ContextFreeGrammar.language, ContextFreeGrammar.Generates, greibToMathlib,
    List.map_map, symToMathlib, Function.comp_def] using h

/-! ## Section 4: Fixed-Width Binary CFHG Codec, Table Fixpoint, and `exists_star_nonempty_in_P` -/

/-- A raw encoded production-RHS symbol slot of a finite CFHG instance. -/
inductive CFHGRawSym where
  -- Unused fixed-width padding slot (erased during decoding).
  | pad
  -- Terminal tuple symbol with tuple-letter tag `tag`.
  | term (tag : ℕ)
  -- Nonterminal symbol `A`.
  | nt (A : ℕ)
  deriving DecidableEq, Repr

/-- A concrete finite CFHG instance with `k = quants.length` word variables, `numNTs` nonterminals
`0 .. numNTs - 1`, start symbol `start`, fixed slot width `maxRhs`, bit-width `slotBits`, and
finite list of rules `rules : List (ℕ × List CFHGRawSym)`. -/
structure CFHGInst where
  -- Quantifier prefix (`true` = `∃`, `false` = `∀`); `k = quants.length`.
  quants : List Bool
  -- Number of nonterminals `N`.
  numNTs : ℕ
  -- Start nonterminal (`start < numNTs`).
  start : ℕ
  -- Fixed maximum RHS length per encoded rule.
  maxRhs : ℕ
  -- Fixed bit-width `W` for encoding nonterminal indices (`numNTs < 2 ^ W`).
  slotBits : ℕ
  -- Rules `(lhs, rhs)` where `rhs.length = maxRhs`.
  rules : List (ℕ × List CFHGRawSym)
  deriving DecidableEq, Repr

/-- Well-formedness of a `CFHGInst`. -/
def CFHGInst.WellFormed (inst : CFHGInst) : Prop :=
  0 < inst.numNTs ∧
  inst.start < inst.numNTs ∧
  0 < inst.slotBits ∧
  inst.numNTs < 2 ^ inst.slotBits ∧
  ∀ r ∈ inst.rules,
    r.1 < inst.numNTs ∧
    r.2.length = inst.maxRhs ∧
    ∀ s ∈ r.2, match s with
      | .pad => True
      | .term tag => tag < 2 ^ inst.slotBits
      | .nt A => A < inst.numNTs

/-- Decodes a list of `CFHGRawSym` slots into `GreibCFG` symbols over `Fin k → Option ℕ`, mapping
`.term tag` to the constant-`some tag` tuple (or `Fin.elim0` when `k = 0`) and dropping `.pad`. -/
def decodeRawRHS (k : ℕ) (rhs : List CFHGRawSym) : List (Sym ℕ (Fin k → Option ℕ)) :=
  rhs.filterMap fun s =>
    match s with
    | .pad => none
    | .term tag => some (Sym.tm (fun _ => some tag))
    | .nt A => some (Sym.nt A)

/-- Decodes a `CFHGInst` into a concrete `GreibCFG ℕ (Fin inst.quants.length → Option ℕ)`. -/
def CFHGInst.toGreibCFG (inst : CFHGInst) : GreibCFG ℕ (Fin inst.quants.length → Option ℕ) where
  start := inst.start
  rules := inst.rules.map fun r => ⟨r.1, decodeRawRHS inst.quants.length r.2⟩

/-- Decodes a `CFHGInst` into a Frenkel–Sheinvald `CFHG ℕ` using Mathlib `ContextFreeGrammar`. -/
def CFHGInst.toCFHG (inst : CFHGInst) : CFHG ℕ where
  k := inst.quants.length
  quants := fun j => inst.quants[j.val]
  hat := greibToMathlib inst.toGreibCFG

/-- A `CFHGInst` is `∃*` iff every entry of `inst.quants` is `true`. -/
theorem CFHGInst.isExistsStar_iff (inst : CFHGInst) :
    IsExistsStar inst.toCFHG ↔ inst.quants.all id = true := by
  simp only [IsExistsStar, CFHGInst.toCFHG, List.all_eq_true, id_eq]
  constructor
  · intro h b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    exact h ⟨i, hi⟩
  · intro h i
    exact h _ (List.getElem_mem i.isLt)

/-- Exact characterization of `(hyperlanguage inst.toCFHG).Nonempty` via `nullableSet` (for
`k = 0`) and `productiveSet` (for `k ≥ 1`) on `inst.toGreibCFG`. -/
theorem CFHGInst.exists_star_nonempty_iff (inst : CFHGInst) (hEx : inst.quants.all id = true) :
    (hyperlanguage inst.toCFHG).Nonempty ↔
      if inst.quants.length = 0 then inst.start ∈ nullableSet inst.toGreibCFG
      else inst.start ∈ productiveSet inst.toGreibCFG := by
  have hEx' : IsExistsStar inst.toCFHG := (inst.isExistsStar_iff).mpr hEx
  rw [exists_star_nonempty_split inst.toCFHG hEx']
  change (if inst.quants.length = 0 then [] ∈ (greibToMathlib inst.toGreibCFG).language
    else (greibToMathlib inst.toGreibCFG).language.Nonempty) ↔ _
  rw [← greib_lang_eq_mathlib inst.toGreibCFG]
  split_ifs
  · exact greibCFG_nil_mem_lang_iff inst.toGreibCFG
  · exact greibCFG_lang_nonempty_iff inst.toGreibCFG

/-! ### 4A. Bounded-Round Fixpoint Specification (`instReachRound`) and Table-Backed Algorithm -/

/-- Exact round-`t` reachability predicate on nonterminals `a` for a `CFHGInst`:
when `allowTerm = false` (`k = 0` nullability), only `.pad` and `.nt` symbols are allowed;
when `allowTerm = true` (`k ≥ 1` productivity), `.term` symbols are also allowed. -/
def instReachRound (allowTerm : Bool) (inst : CFHGInst) : ℕ → ℕ → Bool
  | 0, _ => false
  | t + 1, a =>
    instReachRound allowTerm inst t a ||
    inst.rules.any fun r =>
      (r.1 == a) &&
      r.2.all fun s =>
        match s with
        | .pad => true
        | .term _ => allowTerm
        | .nt B => instReachRound allowTerm inst t B

/-- Monotonicity of `instReachRound` in the round index `t`. -/
theorem instReachRound_mono (allowTerm : Bool) (inst : CFHGInst) {t : ℕ} {a : ℕ}
    (h : instReachRound allowTerm inst t a = true) :
    instReachRound allowTerm inst (t + 1) a = true := by
  simp [instReachRound, h]

/-- Soundness of `instReachRound false` (nullability). -/
theorem instReachRound_false_sound (inst : CFHGInst) :
    ∀ t a, instReachRound false inst t a = true → a ∈ nullableSet inst.toGreibCFG := by
  intro t
  induction t with
  | zero => intro a h; simp [instReachRound] at h
  | succ t ih =>
    intro a h
    simp only [instReachRound, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, List.all_eq_true] at h
    rcases h with hprev | ⟨r, hr, rfl, hall⟩
    · exact ih a hprev
    · have hrG : (⟨r.1, decodeRawRHS inst.quants.length r.2⟩ :
          Rule ℕ (Fin inst.quants.length → Option ℕ)) ∈ inst.toGreibCFG.rules :=
        List.mem_map.mpr ⟨r, hr, rfl⟩
      apply nullableSet_closed hrG
      intro sym hsym
      obtain ⟨s, hs, hsEq⟩ := List.mem_filterMap.mp hsym
      have hsb := hall s hs
      cases s with
      | pad => simp at hsEq
      | term _ => simp at hsb
      | nt B =>
        simp only [Option.some.injEq] at hsEq
        subst hsEq
        exact ih B hsb

/-- Soundness of `instReachRound true` (productivity). -/
theorem instReachRound_true_sound (inst : CFHGInst) :
    ∀ t a, instReachRound true inst t a = true → a ∈ productiveSet inst.toGreibCFG := by
  intro t
  induction t with
  | zero => intro a h; simp [instReachRound] at h
  | succ t ih =>
    intro a h
    simp only [instReachRound, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq, List.all_eq_true] at h
    rcases h with hprev | ⟨r, hr, rfl, hall⟩
    · exact ih a hprev
    · have hrG : (⟨r.1, decodeRawRHS inst.quants.length r.2⟩ :
          Rule ℕ (Fin inst.quants.length → Option ℕ)) ∈ inst.toGreibCFG.rules :=
        List.mem_map.mpr ⟨r, hr, rfl⟩
      apply productiveSet_closed hrG
      intro sym hsym
      obtain ⟨s, hs, hsEq⟩ := List.mem_filterMap.mp hsym
      have hsb := hall s hs
      cases s with
      | pad => simp at hsEq
      | term _ =>
        simp only [Option.some.injEq] at hsEq
        subst hsEq
        trivial
      | nt B =>
        simp only [Option.some.injEq] at hsEq
        subst hsEq
        exact ih B hsb

private theorem instReachRound_lt_numNTs (allowTerm : Bool) (inst : CFHGInst)
    (hwf : inst.WellFormed) :
    ∀ t a, instReachRound allowTerm inst t a = true → a < inst.numNTs := by
  intro t
  induction t with
  | zero => intro a h; simp [instReachRound] at h
  | succ t ih =>
    intro a h
    simp only [instReachRound, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      beq_iff_eq] at h
    rcases h with hp | ⟨r, hr, rfl, _⟩
    · exact ih a hp
    · exact (hwf.2.2.2.2 r hr).1

private def reachCard (allowTerm : Bool) (inst : CFHGInst) (t : ℕ) : ℕ :=
  ((List.range inst.numNTs).filter fun a => instReachRound allowTerm inst t a).length

private theorem reachCard_le (allowTerm : Bool) (inst : CFHGInst) (t : ℕ) :
    reachCard allowTerm inst t ≤ inst.numNTs := by
  calc reachCard allowTerm inst t
      ≤ (List.range inst.numNTs).length := List.length_filter_le _ _
    _ = inst.numNTs := List.length_range

private theorem reachCard_step_or_fix (allowTerm : Bool) (inst : CFHGInst)
    (hwf : inst.WellFormed) (t : ℕ) :
    (∀ a, instReachRound allowTerm inst (t + 1) a = instReachRound allowTerm inst t a) ∨
    reachCard allowTerm inst t < reachCard allowTerm inst (t + 1) := by
  by_cases hfix : ∀ a, instReachRound allowTerm inst (t + 1) a = instReachRound allowTerm inst t a
  · exact Or.inl hfix
  · right
    push Not at hfix
    obtain ⟨a₀, ha₀⟩ := hfix
    have h1 : instReachRound allowTerm inst (t + 1) a₀ = true ∧
        instReachRound allowTerm inst t a₀ = false := by
      cases h0 : instReachRound allowTerm inst t a₀
      · cases h1' : instReachRound allowTerm inst (t + 1) a₀
        · exact absurd (h1'.trans h0.symm) ha₀
        · exact ⟨rfl, rfl⟩
      · have := instReachRound_mono allowTerm inst h0
        exact absurd (this.trans h0.symm) ha₀
    have ha₀_lt : a₀ < inst.numNTs := instReachRound_lt_numNTs allowTerm inst hwf (t + 1) a₀ h1.1
    have hnodup : ((List.range inst.numNTs).filter (instReachRound allowTerm inst t)).Nodup :=
      (List.nodup_range).filter _
    have hnotmem : a₀ ∉ (List.range inst.numNTs).filter (instReachRound allowTerm inst t) := by
      simp [h1.2]
    have hsub : ∀ x ∈ a₀ :: (List.range inst.numNTs).filter (instReachRound allowTerm inst t),
        x ∈ (List.range inst.numNTs).filter (instReachRound allowTerm inst (t + 1)) := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_filter.mpr ⟨List.mem_range.mpr ha₀_lt, h1.1⟩
      · obtain ⟨hxR, hxT⟩ := List.mem_filter.mp hx'
        exact List.mem_filter.mpr ⟨hxR, instReachRound_mono allowTerm inst hxT⟩
    have hle := (List.nodup_cons.mpr ⟨hnotmem, hnodup⟩).length_le_of_subset hsub
    simpa [reachCard] using hle

private theorem cfhg_list_any_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, hx, h x hx ▸ hp⟩, fun ⟨x, hx, hq⟩ => ⟨x, hx, (h x hx).symm ▸ hq⟩⟩

private theorem cfhg_list_all_congr {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.all p = l.all q := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun hp x hx => h x hx ▸ hp x hx, fun hq x hx => (h x hx).symm ▸ hq x hx⟩

private theorem instReachRound_stable_of_eq (allowTerm : Bool) (inst : CFHGInst) {t : ℕ}
    (heq : ∀ a, instReachRound allowTerm inst (t + 1) a = instReachRound allowTerm inst t a) :
    ∀ k a, instReachRound allowTerm inst (t + k) a = instReachRound allowTerm inst t a := by
  intro k
  induction k with
  | zero => intro a; rfl
  | succ k ih =>
    intro a
    rw [Nat.add_succ]
    have hstep : instReachRound allowTerm inst (t + k + 1) a =
        instReachRound allowTerm inst (t + 1) a := by
      simp only [instReachRound]
      congr 1
      · exact ih a
      · apply cfhg_list_any_congr
        intro r _
        congr 1
        apply cfhg_list_all_congr
        intro s _
        cases s with
        | pad => rfl
        | term _ => rfl
        | nt B => exact ih B
    rw [hstep, heq a]

/-- Fixed-point theorem at round `inst.numNTs`: for every well-formed `inst`,
`instReachRound allowTerm inst (inst.numNTs + 1) a = instReachRound allowTerm inst inst.numNTs a`. -/
theorem instReachRound_fixpoint (allowTerm : Bool) (inst : CFHGInst) (hwf : inst.WellFormed) :
    ∀ a, instReachRound allowTerm inst (inst.numNTs + 1) a =
      instReachRound allowTerm inst inst.numNTs a := by
  have haux : ∀ m, (∃ t ≤ m, ∀ a, instReachRound allowTerm inst (t + 1) a =
      instReachRound allowTerm inst t a) ∨ m ≤ reachCard allowTerm inst m := by
    intro m
    induction m with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ m ih =>
      rcases ih with ⟨t, htm, hfix⟩ | hle
      · exact Or.inl ⟨t, Nat.le_succ_of_le htm, hfix⟩
      · rcases reachCard_step_or_fix allowTerm inst hwf m with hfix | hlt
        · exact Or.inl ⟨m, Nat.le_succ m, hfix⟩
        · exact Or.inr (by omega)
  rcases haux inst.numNTs with ⟨t, ht, hfix⟩ | hfull
  · intro a
    have h1 := instReachRound_stable_of_eq allowTerm inst hfix (inst.numNTs + 1 - t) a
    have h2 := instReachRound_stable_of_eq allowTerm inst hfix (inst.numNTs - t) a
    rw [Nat.add_sub_of_le (Nat.le_succ_of_le ht)] at h1
    rw [Nat.add_sub_of_le ht] at h2
    exact h1.trans h2.symm
  · rcases reachCard_step_or_fix allowTerm inst hwf inst.numNTs with hfix | hlt
    · exact hfix
    · have hle := reachCard_le allowTerm inst (inst.numNTs + 1)
      omega

/-- Exact completeness of `instReachRound false inst inst.numNTs` for nullability. -/
theorem instReachRound_false_iff_nullable (inst : CFHGInst) (hwf : inst.WellFormed) (a : ℕ) :
    instReachRound false inst inst.numNTs a = true ↔ a ∈ nullableSet inst.toGreibCFG := by
  constructor
  · exact instReachRound_false_sound inst inst.numNTs a
  · intro hmem
    rw [mem_nullableSet_iff] at hmem
    obtain ⟨k, hk⟩ := hmem
    have haux : ∀ {n : ℕ} {γ : List (Sym ℕ (Fin inst.quants.length → Option ℕ))},
        YieldsN inst.toGreibCFG n γ [] →
        ∀ s ∈ γ, match s with
          | Sym.tm _ => False
          | Sym.nt B => instReachRound false inst inst.numNTs B = true := by
      intro n γ hy
      generalize hw : ([] : List (Fin inst.quants.length → Option ℕ)) = w at hy
      induction hy with
      | nil => intro _ h; cases h
      | cons_tm _ _ => cases hw
      | cons_nt hr h₁ h₂ ih₁ ih₂ =>
        obtain ⟨hw₁, hw₂⟩ := List.append_eq_nil_iff.mp hw.symm
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · obtain ⟨r, hr_mem, hr_eq⟩ := List.mem_map.mp hr
          have h1 := ih₁ hw₁.symm
          cases hr_eq
          dsimp only
          rw [← instReachRound_fixpoint false inst hwf r.1]
          simp only [instReachRound, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
            beq_iff_eq, List.all_eq_true]
          right
          refine ⟨r, hr_mem, rfl, ?_⟩
          intro sym hsym
          cases sym with
          | pad => rfl
          | term tag =>
            have htm : Sym.tm (fun _ : Fin inst.quants.length => some tag) ∈
                decodeRawRHS inst.quants.length r.2 :=
              List.mem_filterMap.mpr ⟨.term tag, hsym, rfl⟩
            exact False.elim (h1 _ htm)
          | nt B =>
            have hnt : Sym.nt B ∈ decodeRawRHS inst.quants.length r.2 :=
              List.mem_filterMap.mpr ⟨.nt B, hsym, rfl⟩
            exact h1 _ hnt
        · exact ih₂ hw₂.symm s hs'
    exact haux hk (Sym.nt a) (List.mem_cons_self ..)

/-- Exact completeness of `instReachRound true inst inst.numNTs` for productivity. -/
theorem instReachRound_true_iff_productive (inst : CFHGInst) (hwf : inst.WellFormed) (a : ℕ) :
    instReachRound true inst inst.numNTs a = true ↔ a ∈ productiveSet inst.toGreibCFG := by
  constructor
  · exact instReachRound_true_sound inst inst.numNTs a
  · intro hmem
    rw [mem_productiveSet_iff] at hmem
    obtain ⟨w, k, hk⟩ := hmem
    have haux : ∀ {n : ℕ} {γ : List (Sym ℕ (Fin inst.quants.length → Option ℕ))} {u},
        YieldsN inst.toGreibCFG n γ u →
        ∀ s ∈ γ, match s with
          | Sym.tm _ => True
          | Sym.nt B => instReachRound true inst inst.numNTs B = true := by
      intro n γ u hy
      induction hy with
      | nil => intro _ h; cases h
      | cons_tm _ _ ih =>
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · trivial
        · exact ih s hs'
      | cons_nt hr h₁ h₂ ih₁ ih₂ =>
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · obtain ⟨r, hr_mem, hr_eq⟩ := List.mem_map.mp hr
          cases hr_eq
          dsimp only
          rw [← instReachRound_fixpoint true inst hwf r.1]
          simp only [instReachRound, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
            beq_iff_eq, List.all_eq_true]
          right
          refine ⟨r, hr_mem, rfl, ?_⟩
          intro sym hsym
          cases sym with
          | pad => rfl
          | term _ => rfl
          | nt B =>
            have hnt : Sym.nt B ∈ decodeRawRHS inst.quants.length r.2 :=
              List.mem_filterMap.mpr ⟨.nt B, hsym, rfl⟩
            exact ih₁ _ hnt
        · exact ih₂ s hs'
    exact haux hk (Sym.nt a) (List.mem_cons_self ..)

/-- Exact operational step-counted scan of a single rule's RHS against a Boolean reachability
table `tab : List Bool`, returning `(rhsSatisfied, stepsUsed)`. -/
def scanRhsCounted (allowTerm : Bool) (tab : List Bool) : List CFHGRawSym → Bool × ℕ
  | [] => (true, 1)
  | s :: rest =>
    let ok := match s with
      | .pad => true
      | .term _ => allowTerm
      | .nt B => tab.getD B false
    let res := scanRhsCounted allowTerm tab rest
    (ok && res.1, res.2 + 1)

/-- Correctness and exact step count of `scanRhsCounted`. -/
theorem scanRhsCounted_spec (allowTerm : Bool) (tab : List Bool) (rhs : List CFHGRawSym) :
    (scanRhsCounted allowTerm tab rhs).1 =
      rhs.all (fun s => match s with
        | .pad => true | .term _ => allowTerm | .nt B => tab.getD B false) ∧
    (scanRhsCounted allowTerm tab rhs).2 = rhs.length + 1 := by
  induction rhs with
  | nil => simp [scanRhsCounted]
  | cons s rest ih =>
    simp only [scanRhsCounted, List.all_cons, List.length_cons]
    rw [ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- Step-counted scan of all rules for a single target nonterminal `a` against table `tab`. -/
def scanRulesForNTCounted (allowTerm : Bool) (tab : List Bool) (a : ℕ) :
    List (ℕ × List CFHGRawSym) → Bool × ℕ
  | [] => (false, 1)
  | r :: rest =>
    let rhs := scanRhsCounted allowTerm tab r.2
    let tail := scanRulesForNTCounted allowTerm tab a rest
    (((r.1 == a) && rhs.1) || tail.1, rhs.2 + tail.2 + 1)

/-- Correctness and step bound of `scanRulesForNTCounted`. -/
theorem scanRulesForNTCounted_spec (allowTerm : Bool) (tab : List Bool) (a : ℕ)
    (M : ℕ) (rs : List (ℕ × List CFHGRawSym)) (hM : ∀ r ∈ rs, r.2.length = M) :
    (scanRulesForNTCounted allowTerm tab a rs).1 =
      rs.any (fun r => (r.1 == a) && r.2.all fun s =>
        match s with | .pad => true | .term _ => allowTerm | .nt B => tab.getD B false) ∧
    (scanRulesForNTCounted allowTerm tab a rs).2 = rs.length * (M + 2) + 1 := by
  induction rs with
  | nil => simp [scanRulesForNTCounted]
  | cons r rest ih =>
    have hr := hM r (List.mem_cons_self ..)
    have hrest := ih (fun x hx => hM x (List.mem_cons_of_mem _ hx))
    have hsc := scanRhsCounted_spec allowTerm tab r.2
    simp only [scanRulesForNTCounted, List.any_cons, List.length_cons]
    rw [hsc.1, hsc.2, hrest.1, hrest.2, hr]
    exact ⟨rfl, by ring⟩

/-- One operational step-counted round updating the full `N`-entry reachability table `tab`. -/
def stepTableCounted (allowTerm : Bool) (inst : CFHGInst) (tab : List Bool) : List Bool × ℕ :=
  let entries := (List.range inst.numNTs).map fun a =>
    let res := scanRulesForNTCounted allowTerm tab a inst.rules
    (tab.getD a false || res.1, res.2 + 1)
  (entries.map Prod.fst, (entries.map Prod.snd).sum + 1)

/-- Exact entry semantics, length preservation, and step count of `stepTableCounted`. -/
theorem stepTableCounted_spec (allowTerm : Bool) (inst : CFHGInst) (hwf : inst.WellFormed)
    (tab : List Bool) :
    (stepTableCounted allowTerm inst tab).1.length = inst.numNTs ∧
    (∀ a < inst.numNTs,
      (stepTableCounted allowTerm inst tab).1.getD a false =
        (tab.getD a false || inst.rules.any fun r =>
          (r.1 == a) && r.2.all fun s =>
            match s with | .pad => true | .term _ => allowTerm | .nt B => tab.getD B false)) ∧
    (stepTableCounted allowTerm inst tab).2 =
      inst.numNTs * (inst.rules.length * (inst.maxRhs + 2) + 2) + 1 := by
  have hM : ∀ r ∈ inst.rules, r.2.length = inst.maxRhs :=
    fun r hr => (hwf.2.2.2.2 r hr).2.1
  have hlen : (stepTableCounted allowTerm inst tab).1.length = inst.numNTs := by
    simp [stepTableCounted]
  refine ⟨hlen, ?_, ?_⟩
  · intro a ha
    have ha' : a < (stepTableCounted allowTerm inst tab).1.length := by simpa [hlen] using ha
    rw [List.getD_eq_getElem _ _ ha']
    simp only [stepTableCounted, List.getElem_map, List.getElem_range]
    rw [(scanRulesForNTCounted_spec allowTerm tab a inst.maxRhs inst.rules hM).1]
  · simp only [stepTableCounted, List.map_map]
    have hconst : ((List.range inst.numNTs).map (Prod.snd ∘ fun a =>
        let p := scanRulesForNTCounted allowTerm tab a inst.rules
        (tab.getD a false || p.1, p.2 + 1))) =
        List.replicate inst.numNTs (inst.rules.length * (inst.maxRhs + 2) + 2) := by
      apply List.ext_getElem
      · simp
      · intro i hi₁ hi₂
        simp only [List.getElem_map, Function.comp_apply, List.getElem_range, List.getElem_replicate]
        rw [(scanRulesForNTCounted_spec allowTerm tab i inst.maxRhs inst.rules hM).2]
    rw [hconst]
    have hsum : ∀ n c : ℕ, (List.replicate n c).sum = n * c := by
      intro n c
      induction n with
      | zero => simp
      | succ m ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
    rw [hsum]

/-- Iterates `stepTableCounted` for `t` rounds from the all-`false` table of length `N`,
accumulating the exact total operational step count. -/
def runFixpointCounted (allowTerm : Bool) (inst : CFHGInst) : ℕ → List Bool × ℕ
  | 0 => (List.replicate inst.numNTs false, inst.numNTs + 1)
  | t + 1 =>
    let prev := runFixpointCounted allowTerm inst t
    let nxt := stepTableCounted allowTerm inst prev.1
    (nxt.1, prev.2 + nxt.2)

/-- Exact correctness and operational step formula for `runFixpointCounted` at every round `t`. -/
theorem runFixpointCounted_spec (allowTerm : Bool) (inst : CFHGInst) (hwf : inst.WellFormed) :
    ∀ t : ℕ,
      (runFixpointCounted allowTerm inst t).1.length = inst.numNTs ∧
      (∀ a : ℕ, (runFixpointCounted allowTerm inst t).1.getD a false =
        instReachRound allowTerm inst t a) ∧
      (runFixpointCounted allowTerm inst t).2 =
        inst.numNTs + 1 + t * (inst.numNTs * (inst.rules.length * (inst.maxRhs + 2) + 2) + 1) := by
  intro t
  induction t with
  | zero =>
    refine ⟨by simp [runFixpointCounted], ?_, by simp [runFixpointCounted]⟩
    intro a
    simp only [runFixpointCounted, instReachRound]
    by_cases ha : a < inst.numNTs
    · rw [List.getD_eq_getElem _ _ (by simp [ha]), List.getElem_replicate]
    · rw [List.getD_eq_default _ _ (by simp; omega)]
  | succ t ih =>
    obtain ⟨hlen, htab, hsteps⟩ := ih
    have hst := stepTableCounted_spec allowTerm inst hwf (runFixpointCounted allowTerm inst t).1
    refine ⟨hst.1, ?_, ?_⟩
    · intro a
      by_cases ha : a < inst.numNTs
      · simp only [runFixpointCounted]
        rw [hst.2.1 a ha, htab a]
        simp only [instReachRound]
        congr 1
        apply cfhg_list_any_congr
        intro r _
        congr 1
        apply cfhg_list_all_congr
        intro s _
        cases s with
        | pad => rfl
        | term _ => rfl
        | nt B => exact htab B
      · simp only [runFixpointCounted]
        rw [List.getD_eq_default _ _ (by rw [hst.1]; omega)]
        cases hr : instReachRound allowTerm inst (t + 1) a
        · rfl
        · exact absurd (instReachRound_lt_numNTs allowTerm inst hwf (t + 1) a hr) ha
    · simp only [runFixpointCounted, hsteps, hst.2.2]
      ring

/-- Exact decidability of `∃*` CFHG nonemptiness on `CFHGInst` using the table-backed algorithm. -/
def decideExistsStarInst (inst : CFHGInst) : Bool :=
  inst.quants.all id &&
  (runFixpointCounted (decide (0 < inst.quants.length)) inst inst.numNTs).1.getD inst.start false

/-- Soundness and completeness of `decideExistsStarInst` for every well-formed `CFHGInst`. -/
theorem decideExistsStarInst_iff (inst : CFHGInst) (hwf : inst.WellFormed) :
    decideExistsStarInst inst = true ↔
      IsExistsStar inst.toCFHG ∧ (hyperlanguage inst.toCFHG).Nonempty := by
  have hrun := (runFixpointCounted_spec (decide (0 < inst.quants.length)) inst hwf inst.numNTs).2.1
    inst.start
  simp only [decideExistsStarInst, hrun, Bool.and_eq_true, ← inst.isExistsStar_iff]
  constructor
  · rintro ⟨hEx, hreach⟩
    refine ⟨hEx, ?_⟩
    rw [inst.exists_star_nonempty_iff ((inst.isExistsStar_iff).mp hEx)]
    split_ifs with hk
    · simp only [hk, Nat.lt_irrefl, decide_false] at hreach
      exact (instReachRound_false_iff_nullable inst hwf inst.start).mp hreach
    · have hpos : 0 < inst.quants.length := Nat.pos_of_ne_zero hk
      simp only [hpos, decide_true] at hreach
      exact (instReachRound_true_iff_productive inst hwf inst.start).mp hreach
  · rintro ⟨hEx, hne⟩
    refine ⟨hEx, ?_⟩
    rw [inst.exists_star_nonempty_iff ((inst.isExistsStar_iff).mp hEx)] at hne
    split_ifs at hne with hk
    · simp only [hk, Nat.lt_irrefl, decide_false]
      exact (instReachRound_false_iff_nullable inst hwf inst.start).mpr hne
    · have hpos : 0 < inst.quants.length := Nat.pos_of_ne_zero hk
      simp only [hpos, decide_true]
      exact (instReachRound_true_iff_productive inst hwf inst.start).mpr hne

/-! ### 4B. Fixed-Width Binary Codec and Polynomial-Time Decider Witness (`exists_star_nonempty_in_P`) -/

/-- Encodes a single `CFHGRawSym` in `W + 2` bits. -/
def encodeRawSym (W : ℕ) : CFHGRawSym → Word
  | .pad => [false, false] ++ natToBits W 0
  | .term tag => [false, true] ++ natToBits W tag
  | .nt A => [true, false] ++ natToBits W A

/-- Exact bit-length of `encodeRawSym W s` is `W + 2`. -/
@[simp] theorem encodeRawSym_length (W : ℕ) (s : CFHGRawSym) :
    (encodeRawSym W s).length = W + 2 := by
  cases s <;> simp [encodeRawSym]

/-- Decodes a `(W + 2)`-bit word into `Option CFHGRawSym`. -/
def decodeRawSym (W : ℕ) (bits : Word) : Option CFHGRawSym :=
  if bits.length = W + 2 then
    match bits with
    | false :: false :: rest => if bitsToNat rest = 0 then some .pad else none
    | false :: true :: rest => some (.term (bitsToNat rest))
    | true :: false :: rest => some (.nt (bitsToNat rest))
    | _ => none
  else none

/-- Exact round-trip law for `encodeRawSym` / `decodeRawSym`. -/
theorem decodeRawSym_encodeRawSym {W : ℕ} {s : CFHGRawSym}
    (hs : match s with | .pad => True | .term t => t < 2 ^ W | .nt A => A < 2 ^ W) :
    decodeRawSym W (encodeRawSym W s) = some s := by
  have hlen : (encodeRawSym W s).length = W + 2 := encodeRawSym_length W s
  unfold decodeRawSym
  simp only [hlen, ↓reduceIte]
  cases s with
  | pad => simp [encodeRawSym, bitsToNat_natToBits]
  | term tag => simp [encodeRawSym, bitsToNat_natToBits_of_lt hs]
  | nt A => simp [encodeRawSym, bitsToNat_natToBits_of_lt hs]

/-- Encodes one rule `(lhs, rhs)` in exact width `W + M * (W + 2)` bits. -/
def encodeCFHGRule (W : ℕ) (r : ℕ × List CFHGRawSym) : Word :=
  natToBits W r.1 ++ r.2.flatMap (encodeRawSym W)

/-- Exact bit-length of `encodeCFHGRule W r`. -/
theorem encodeCFHGRule_length (W M : ℕ) (r : ℕ × List CFHGRawSym) (hr : r.2.length = M) :
    (encodeCFHGRule W r).length = W + M * (W + 2) := by
  unfold encodeCFHGRule
  rw [List.length_append, natToBits_length, List.length_flatMap]
  have hsum : (r.2.map fun s => (encodeRawSym W s).length).sum = M * (W + 2) := by
    have hmap : (r.2.map fun s => (encodeRawSym W s).length) = List.replicate M (W + 2) := by
      apply List.ext_getElem
      · simp [hr]
      · intro i hi₁ hi₂; simp
    rw [hmap]
    clear hmap hr
    induction M with
    | zero => simp
    | succ m ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
  rw [hsum]

/-- Decodes `m` raw symbols of width `W + 2` from a bitstring. -/
def decodeRawSyms (W : ℕ) : ℕ → Word → Option (List CFHGRawSym)
  | 0, rest => if rest.isEmpty then some [] else none
  | m + 1, bits =>
    match decodeRawSym W (bits.take (W + 2)), decodeRawSyms W m (bits.drop (W + 2)) with
    | some s, some rest => some (s :: rest)
    | _, _ => none

/-- Round-trip law for `decodeRawSyms`. -/
theorem decodeRawSyms_encode (W : ℕ) :
    ∀ (rs : List CFHGRawSym),
      (∀ s ∈ rs, match s with | .pad => True | .term t => t < 2 ^ W | .nt A => A < 2 ^ W) →
      decodeRawSyms W rs.length (rs.flatMap (encodeRawSym W)) = some rs
  | [], _ => rfl
  | s :: rs, hs => by
    have h0 := hs s (List.mem_cons_self ..)
    have hrest := decodeRawSyms_encode W rs (fun x hx => hs x (List.mem_cons_of_mem _ hx))
    have hlen : (encodeRawSym W s).length = W + 2 := encodeRawSym_length W s
    simp only [List.length_cons, List.flatMap_cons, decodeRawSyms]
    rw [List.take_left' hlen, List.drop_left' hlen, decodeRawSym_encodeRawSym h0, hrest]

/-- Decodes a single rule of width `W + M * (W + 2)`. -/
def decodeCFHGRule (W M : ℕ) (bits : Word) : Option (ℕ × List CFHGRawSym) :=
  if bits.length = W + M * (W + 2) then
    match decodeRawSyms W M (bits.drop W) with
    | some rhs => some (bitsToNat (bits.take W), rhs)
    | none => none
  else none

/-- Decodes `R` rules from a body bitstring. -/
def decodeCFHGRules (W M : ℕ) : ℕ → Word → Option (List (ℕ × List CFHGRawSym))
  | 0, rest => if rest.isEmpty then some [] else none
  | r + 1, bits =>
    let stride := W + M * (W + 2)
    match decodeCFHGRule W M (bits.take stride), decodeCFHGRules W M r (bits.drop stride) with
    | some rule, some rest => some (rule :: rest)
    | _, _ => none

/-- Complete binary encoding of a `CFHGInst` using `pairWord` framing. -/
def encodeCFHG (inst : CFHGInst) : Word :=
  let uN := List.replicate inst.numNTs true
  let uS := List.replicate inst.start true
  let uM := List.replicate inst.maxRhs true
  let uW := List.replicate inst.slotBits true
  let uR := List.replicate inst.rules.length true
  let body := inst.rules.flatMap (encodeCFHGRule inst.slotBits)
  pairWord (pairWord inst.quants (pairWord uN (pairWord uS uM)))
           (pairWord (pairWord uW uR) body)

/-- Total binary decoder for `encodeCFHG`, enforcing framing, unary bounds, and well-formedness. -/
def decodeCFHG (x : Word) : Option CFHGInst :=
  match unpairWord x with
  | none => none
  | some (h1, h2) =>
    match unpairWord h1, unpairWord h2 with
    | some (quants, h1b), some (h2a, body) =>
      match unpairWord h1b, unpairWord h2a with
      | some (uN, h1c), some (uW, uR) =>
        match unpairWord h1c with
        | some (uS, uM) =>
          if uN.all id && uS.all id && uM.all id && uW.all id && uR.all id then
            let N := uN.length; let S := uS.length; let M := uM.length
            let W := uW.length; let R := uR.length
            if 0 < N && S < N && 0 < W && N < 2 ^ W then
              match decodeCFHGRules W M R body with
              | none => none
              | some rules =>
                if rules.all fun r => decide (r.1 < N) && r.2.all fun sym =>
                    match sym with | .pad => true | .term _ => true | .nt A => decide (A < N) then
                  some ⟨quants, N, S, M, W, rules⟩
                else none
            else none
          else none
        | none => none
      | _, _ => none
    | _, _ => none

private theorem bitsToNat_lt_two_pow : ∀ (bs : Word), bitsToNat bs < 2 ^ bs.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt_two_pow bs
    simp only [bitsToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

private theorem decodeRawSyms_wf (W : ℕ) :
    ∀ (m : ℕ) (b : Word) (ss : List CFHGRawSym),
      decodeRawSyms W m b = some ss →
      ss.length = m ∧ ∀ s ∈ ss, match s with
        | .pad => True | .term tag => tag < 2 ^ W | .nt _ => True
  | 0, b, ss, hs => by
    simp only [decodeRawSyms] at hs
    split_ifs at hs
    injection hs with hs; subst hs
    exact ⟨rfl, fun _ h => by cases h⟩
  | m + 1, b, ss, hs => by
    simp only [decodeRawSyms] at hs
    cases hs1 : decodeRawSym W (b.take (W + 2)) with
    | none => simp [hs1] at hs
    | some s0 =>
      cases hs2 : decodeRawSyms W m (b.drop (W + 2)) with
      | none => simp [hs1, hs2] at hs
      | some ss' =>
        simp only [hs1, hs2, Option.some.injEq] at hs
        subst hs
        obtain ⟨hl', hmem'⟩ := decodeRawSyms_wf W m _ _ hs2
        refine ⟨by simp [hl'], fun s hsm => ?_⟩
        rcases List.mem_cons.mp hsm with rfl | hsm'
        · unfold decodeRawSym at hs1
          split_ifs at hs1 with hbl
          cases hbt : b.take (W + 2) with
          | nil => simp [hbt] at hbl
          | cons b0 rest0 =>
            cases rest0 with
            | nil => simp [hbt] at hbl
            | cons b1 rest1 =>
              have hrl : rest1.length = W := by rw [hbt] at hbl; simp at hbl; omega
              rw [hbt] at hs1
              cases b0 <;> cases b1 <;> simp only [Option.some.injEq] at hs1
              · split_ifs at hs1
                injection hs1 with hs1; subst hs1; trivial
              · subst hs1; simpa [hrl] using bitsToNat_lt_two_pow rest1
              · subst hs1; trivial
              · cases hs1
        · exact hmem' s hsm'

private theorem decodeCFHGRules_wf (W M : ℕ) :
    ∀ (R : ℕ) (b : Word) (rs : List (ℕ × List CFHGRawSym)),
      decodeCFHGRules W M R b = some rs →
      rs.length = R ∧ ∀ r ∈ rs, r.2.length = M ∧ ∀ s ∈ r.2,
        match s with | .pad => True | .term tag => tag < 2 ^ W | .nt _ => True
  | 0, b, rs, hr => by
    simp only [decodeCFHGRules] at hr
    split_ifs at hr
    injection hr with hr; subst hr
    exact ⟨rfl, fun _ h => by cases h⟩
  | R + 1, b, rs, hr => by
    simp only [decodeCFHGRules] at hr
    cases hr1 : decodeCFHGRule W M (b.take (W + M * (W + 2))) with
    | none => rw [hr1] at hr; cases hr
    | some r0 =>
      cases hr2 : decodeCFHGRules W M R (b.drop (W + M * (W + 2))) with
      | none => rw [hr1, hr2] at hr; cases hr
      | some rs0 =>
        rw [hr1, hr2] at hr
        injection hr with hr; subst hr
        obtain ⟨hl', hmem'⟩ := decodeCFHGRules_wf W M R _ _ hr2
        refine ⟨by simp [hl'], fun r hrm => ?_⟩
        rcases List.mem_cons.mp hrm with rfl | hrm'
        · unfold decodeCFHGRule at hr1
          split_ifs at hr1
          cases hsy : decodeRawSyms W M _ with
          | none => rw [hsy] at hr1; cases hr1
          | some ss =>
            rw [hsy] at hr1
            injection hr1 with hr1; subst hr1
            exact decodeRawSyms_wf W M _ _ hsy
        · exact hmem' r hrm'

private theorem unpairWord_lengths_le {w a b : Word} (h : unpairWord w = some (a, b)) :
    a.length ≤ w.length ∧ b.length ≤ w.length := by
  have heq : w = pairWord a b := unpairWord_sound h
  subst heq
  simp only [pairWord, List.length_append, List.length_replicate, List.length_cons, List.length_nil]
  omega

/-- Every successfully decoded `CFHGInst` is `WellFormed` and has all size parameters bounded by
`x.length`. -/
theorem decodeCFHG_wellFormed_and_bounds {x : Word} {inst : CFHGInst}
    (h : decodeCFHG x = some inst) :
    inst.WellFormed ∧
    inst.numNTs ≤ x.length ∧ inst.maxRhs ≤ x.length ∧ inst.rules.length ≤ x.length := by
  unfold decodeCFHG at h
  cases hx : unpairWord x with
  | none => rw [hx] at h; cases h
  | some p1 =>
    rcases p1 with ⟨h1, h2⟩; have hxlen := unpairWord_lengths_le hx; rw [hx] at h; dsimp only at h
    cases hh1 : unpairWord h1 with
    | none => rw [hh1] at h; cases h
    | some p2 =>
      rcases p2 with ⟨quants, h1b⟩; have hh1len := unpairWord_lengths_le hh1
      cases hh2 : unpairWord h2 with
      | none => rw [hh1, hh2] at h; cases h
      | some p5 =>
        rcases p5 with ⟨h2a, body⟩; have hh2len := unpairWord_lengths_le hh2
        rw [hh1, hh2] at h; dsimp only at h
        cases hh1b : unpairWord h1b with
        | none => rw [hh1b] at h; cases h
        | some p3 =>
          rcases p3 with ⟨uN, h1c⟩; have hh1blen := unpairWord_lengths_le hh1b
          cases hh2a : unpairWord h2a with
          | none => rw [hh1b, hh2a] at h; cases h
          | some p6 =>
            rcases p6 with ⟨uW, uR⟩; have hh2alen := unpairWord_lengths_le hh2a
            rw [hh1b, hh2a] at h; dsimp only at h
            cases hh1c : unpairWord h1c with
            | none => rw [hh1c] at h; cases h
            | some p4 =>
              rcases p4 with ⟨uS, uM⟩; have hh1clen := unpairWord_lengths_le hh1c
              rw [hh1c] at h; dsimp only at h
              split_ifs at h with h1all h2bnd
              cases hrules : decodeCFHGRules uW.length uM.length uR.length body with
              | none => rw [hrules] at h; cases h
              | some rs =>
                rw [hrules] at h; dsimp only at h; split_ifs at h with h3all
                injection h with h; subst h
                simp only [Bool.and_eq_true, decide_eq_true_eq] at h2bnd
                obtain ⟨hrlen, hrule_info⟩ := decodeCFHGRules_wf _ _ _ _ _ hrules
                refine ⟨⟨h2bnd.1.1.1, h2bnd.1.1.2, h2bnd.1.2, h2bnd.2, fun r hr => ?_⟩,
                  Nat.le_trans hh1blen.1 (Nat.le_trans hh1len.2 hxlen.1),
                  Nat.le_trans hh1clen.2 (Nat.le_trans hh1blen.2 (Nat.le_trans hh1len.2 hxlen.1)),
                  by rw [hrlen]; exact Nat.le_trans hh2alen.2 (Nat.le_trans hh2len.1 hxlen.2)⟩
                have hcheck := List.all_eq_true.mp h3all r hr
                simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
                obtain ⟨hrl, htags⟩ := hrule_info r hr
                refine ⟨hcheck.1, hrl, fun s hs => ?_⟩
                cases s with
                | pad => trivial
                | term tag => exact htags _ hs
                | nt A => exact of_decide_eq_true (hcheck.2 _ hs)

/-- Round-trip theorem: every well-formed `CFHGInst` decodes back identically from `encodeCFHG`. -/
theorem decodeCFHG_encodeCFHG {inst : CFHGInst} (hwf : inst.WellFormed) :
    decodeCFHG (encodeCFHG inst) = some inst := by
  have hall_rep : ∀ n : ℕ, (List.replicate n true).all id = true := fun n => by simp
  have hrules_dec : decodeCFHGRules inst.slotBits inst.maxRhs inst.rules.length
      (inst.rules.flatMap (encodeCFHGRule inst.slotBits)) = some inst.rules := by
    have haux : ∀ (rs : List (ℕ × List CFHGRawSym)),
        (∀ r ∈ rs, r.1 < inst.numNTs ∧ r.2.length = inst.maxRhs ∧
          ∀ s ∈ r.2, match s with
            | .pad => True
            | .term tag => tag < 2 ^ inst.slotBits
            | .nt A => A < inst.numNTs) →
        decodeCFHGRules inst.slotBits inst.maxRhs rs.length
          (rs.flatMap (encodeCFHGRule inst.slotBits)) = some rs := by
      intro rs
      induction rs with
      | nil => intro _; rfl
      | cons r rest ih =>
        intro hrs
        have hr0 := hrs r (List.mem_cons_self ..)
        have hrest := ih (fun x hx => hrs x (List.mem_cons_of_mem _ hx))
        have hlen : (encodeCFHGRule inst.slotBits r).length =
            inst.slotBits + inst.maxRhs * (inst.slotBits + 2) :=
          encodeCFHGRule_length inst.slotBits inst.maxRhs r hr0.2.1
        simp only [List.length_cons, List.flatMap_cons, decodeCFHGRules]
        rw [List.take_left' hlen, List.drop_left' hlen]
        have hr_dec : decodeCFHGRule inst.slotBits inst.maxRhs (encodeCFHGRule inst.slotBits r) =
            some r := by
          unfold decodeCFHGRule
          simp only [hlen, ↓reduceIte]
          unfold encodeCFHGRule
          rw [List.take_left' (natToBits_length _ _), List.drop_left' (natToBits_length _ _)]
          have hlhs : bitsToNat (natToBits inst.slotBits r.1) = r.1 :=
            bitsToNat_natToBits_of_lt (Nat.lt_trans hr0.1 hwf.2.2.2.1)
          have hsyms : decodeRawSyms inst.slotBits inst.maxRhs
              (r.2.flatMap (encodeRawSym inst.slotBits)) = some r.2 := by
            rw [← hr0.2.1]
            apply decodeRawSyms_encode
            intro s hs
            have hsm := hr0.2.2 s hs
            cases s with
            | pad => trivial
            | term tag => exact hsm
            | nt A => exact Nat.lt_trans hsm hwf.2.2.2.1
          rw [hlhs, hsyms]
        rw [hr_dec, hrest]
    exact haux inst.rules hwf.2.2.2.2
  unfold decodeCFHG encodeCFHG
  simp only [unpairWord_pairWord, hall_rep, List.length_replicate, Bool.and_self, ↓reduceIte]
  have hbnd : (0 < inst.numNTs && inst.start < inst.numNTs &&
      0 < inst.slotBits && inst.numNTs < 2 ^ inst.slotBits) = true := by
    simp [hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1]
  simp only [hbnd, ↓reduceIte, hrules_dec]
  have hall_rules : (inst.rules.all fun r => decide (r.1 < inst.numNTs) && r.2.all fun sym =>
      match sym with | .pad => true | .term _ => true | .nt A => decide (A < inst.numNTs)) = true := by
    rw [List.all_eq_true]
    intro r hr
    have hrm := hwf.2.2.2.2 r hr
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨hrm.1, fun s hs => ?_⟩
    have hsm := hrm.2.2 s hs
    cases s with
    | pad => rfl
    | term _ => rfl
    | nt A => exact decide_eq_true hsm
  simp only [hall_rules, ↓reduceIte]

/-- The binary decision problem `ExistsStarCFHGNonemptyLang : Word → Bool` for `∃*` CFHG
nonemptiness. -/
def ExistsStarCFHGNonemptyLang : Lang :=
  fun x => match decodeCFHG x with
    | some inst => decideExistsStarInst inst
    | none => false

/-- Exact semantic specification of `ExistsStarCFHGNonemptyLang`. -/
theorem existsStarCFHGNonemptyLang_eq_true_iff (x : Word) :
    ExistsStarCFHGNonemptyLang x = true ↔
      ∃ inst : CFHGInst, decodeCFHG x = some inst ∧
        IsExistsStar inst.toCFHG ∧ (hyperlanguage inst.toCFHG).Nonempty := by
  unfold ExistsStarCFHGNonemptyLang
  cases h : decodeCFHG x with
  | none => simp
  | some inst =>
    have hwf := (decodeCFHG_wellFormed_and_bounds h).1
    simp only [decideExistsStarInst_iff inst hwf]
    constructor
    · intro h1; exact ⟨inst, rfl, h1⟩
    · rintro ⟨inst', hEq, h1⟩; cases hEq; exact h1

/-- Operational step-counted decider returning `(decision, totalSteps)` on binary input `x`,
combining input parsing (`x.length + 1` steps) with `runFixpointCounted`. -/
def decideExistsStarCounted (x : Word) : Bool × ℕ :=
  match decodeCFHG x with
  | none => (false, x.length + 1)
  | some inst =>
    let (tab, fpSteps) := runFixpointCounted (decide (0 < inst.quants.length)) inst inst.numNTs
    (inst.quants.all id && tab.getD inst.start false, x.length + 1 + fpSteps)

/-- Soundness and completeness of `decideExistsStarCounted`. -/
theorem decideExistsStarCounted_correct (x : Word) :
    (decideExistsStarCounted x).1 = ExistsStarCFHGNonemptyLang x := by
  unfold decideExistsStarCounted ExistsStarCFHGNonemptyLang
  cases h : decodeCFHG x <;> rfl

/-- Exact polynomial operational step bound `≤ 12 * (x.length + 1) ^ 4` for
`decideExistsStarCounted` on every binary input `x : Word`. -/
theorem decideExistsStarCounted_steps_le (x : Word) :
    (decideExistsStarCounted x).2 ≤ (⟨12, 4⟩ : PolyBound).eval x.length := by
  unfold decideExistsStarCounted PolyBound.eval
  set L := x.length + 1
  have hLpos : 1 ≤ L := Nat.succ_pos _
  cases h : decodeCFHG x with
  | none =>
    have h1 : L ≤ L ^ 4 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := Nat.pow_le_pow_right hLpos (by decide)
    dsimp only
    omega
  | some inst =>
    obtain ⟨hwf, hN, hM, hR⟩ := decodeCFHG_wellFormed_and_bounds h
    have hst := (runFixpointCounted_spec (decide (0 < inst.quants.length)) inst hwf inst.numNTs).2.2
    dsimp only
    rw [hst]
    have hN' : inst.numNTs ≤ L := by omega
    have hM' : inst.maxRhs + 2 ≤ 2 * L := by omega
    have hR' : inst.rules.length ≤ L := by omega
    have hsq : 1 ≤ L ^ 2 := Nat.one_le_pow 2 L hLpos
    have hcu : 1 ≤ L ^ 3 := Nat.one_le_pow 3 L hLpos
    have hL4 : L ≤ L ^ 4 := by
      calc L = L ^ 1 := (pow_one L).symm
        _ ≤ L ^ 4 := Nat.pow_le_pow_right hLpos (by decide)
    have h1 : inst.rules.length * (inst.maxRhs + 2) + 2 ≤ 4 * L ^ 2 := by
      have hm := Nat.mul_le_mul hR' hM'
      calc inst.rules.length * (inst.maxRhs + 2) + 2
          ≤ L * (2 * L) + 2 * L ^ 2 := Nat.add_le_add hm (by omega)
        _ = 4 * L ^ 2 := by ring
    have h2 : inst.numNTs * (inst.rules.length * (inst.maxRhs + 2) + 2) + 1 ≤ 5 * L ^ 3 := by
      have hm := Nat.mul_le_mul hN' h1
      calc inst.numNTs * (inst.rules.length * (inst.maxRhs + 2) + 2) + 1
          ≤ L * (4 * L ^ 2) + L ^ 3 := Nat.add_le_add hm hcu
        _ = 5 * L ^ 3 := by ring
    have h3 : inst.numNTs * (inst.numNTs * (inst.rules.length * (inst.maxRhs + 2) + 2) + 1) ≤
        5 * L ^ 4 := by
      calc inst.numNTs * (inst.numNTs * (inst.rules.length * (inst.maxRhs + 2) + 2) + 1)
          ≤ L * (5 * L ^ 3) := Nat.mul_le_mul hN' h2
        _ = 5 * L ^ 4 := by ring
    omega

/-- A concrete polynomial-time step-counted decider witness for a binary language `L : Lang`. -/
structure PolyTimeDeciderWitness (L : Lang) where
  -- Executable step-counted decider returning `(output, stepCount)`.
  runCounted : Word → Bool × ℕ
  -- Explicit polynomial step clock `c * (n + 1) ^ d`.
  clock : PolyBound
  -- Soundness and completeness on every binary input.
  correct : ∀ x : Word, (runCounted x).1 = L x
  -- Operational step count stays within the polynomial clock on every input.
  step_le : ∀ x : Word, (runCounted x).2 ≤ clock.eval x.length

/-- **Frenkel–Sheinvald (GandALF 2022, Theorem 15) — `exists_star_nonempty_in_P`:**
The `∃*` context-free hypergrammar nonemptiness problem `ExistsStarCFHGNonemptyLang`
(respecting the exact `k = 0` nullability vs. `k ≥ 1` productivity split) admits a concrete
operational polynomial-time decider (`≤ 12 * (|x| + 1) ^ 4` counted steps), discharging the
open `atlas-lean@31881823` `WantedExt` specification `exists_star_nonempty_in_P`. -/
def exists_star_nonempty_in_P : PolyTimeDeciderWitness ExistsStarCFHGNonemptyLang where
  runCounted := decideExistsStarCounted
  clock := ⟨12, 4⟩
  correct := decideExistsStarCounted_correct
  step_le := decideExistsStarCounted_steps_le

/-- Concrete encoded `k = 0` productive-but-not-nullable instance (`decide = false`). -/
def k0NonNullInst : CFHGInst :=
  ⟨[], 1, 0, 1, 1, [(0, [.term 0])]⟩

/-- Concrete encoded `k = 1` productive-but-not-nullable instance (`decide = true`). -/
def k1NonNullInst : CFHGInst :=
  ⟨[true], 1, 0, 1, 1, [(0, [.term 0])]⟩

/-- Concrete encoded `k = 0` nullable instance (`decide = true`). -/
def k0NullInst : CFHGInst :=
  ⟨[], 1, 0, 1, 1, [(0, [.pad])]⟩

/-- Kernel-verified executable checks of `decideExistsStarCounted` on encoded `k = 0` and
`k = 1` witnesses separating nullability from productivity. -/
theorem witness_encoded_k0_vs_k1_decide :
    ExistsStarCFHGNonemptyLang (encodeCFHG k0NonNullInst) = false ∧
    ExistsStarCFHGNonemptyLang (encodeCFHG k1NonNullInst) = true ∧
    ExistsStarCFHGNonemptyLang (encodeCFHG k0NullInst) = true := by
  decide

/-! ## Section 5: `∀∃` and `∃∀` CFHG Nonemptiness Undecidability (Frenkel–Sheinvald 2022) -/

/-- A `2`-variable CFHG whose quantifier prefix is `∀∃` (`[false, true]`). -/
def IsForallExists {T : Type*} (G : CFHG T) : Prop :=
  G.k = 2 ∧ List.ofFn G.quants = [false, true]

/-- A `2`-variable CFHG whose quantifier prefix is `∃∀` (`[true, false]`). -/
def IsExistsForall {T : Type*} (G : CFHG T) : Prop :=
  G.k = 2 ∧ List.ofFn G.quants = [true, false]

/-- Builds a `2`-variable tuple letter `Fin 2 → Option T` from two optional letters. -/
def mkPair2 {T : Type*} (a b : Option T) : Fin 2 → Option T :=
  fun i => if i.val = 0 then a else b

/-- Track-`0` embedding of a word `w` into the `2`-tuple alphabet `Fin 2 → Option T`. -/
def embedTrack0 {T : Type*} (w : List T) : List (Fin 2 → Option T) :=
  w.map fun a => mkPair2 (some a) none

/-- Track-`1` embedding of a word `w` into the `2`-tuple alphabet `Fin 2 → Option T`. -/
def embedTrack1 {T : Type*} (w : List T) : List (Fin 2 → Option T) :=
  w.map fun b => mkPair2 none (some b)

/-- Track-`0` erasure of `embedTrack0 w₁ ++ embedTrack1 w₂` recovers `w₁`. -/
theorem filterMap_track0_embed {T : Type*} (w₁ w₂ : List T) :
    ((embedTrack0 w₁ ++ embedTrack1 w₂).map fun t => t ⟨0, by decide⟩).filterMap id = w₁ := by
  simp only [embedTrack0, embedTrack1, List.map_append, List.map_map, List.filterMap_append,
    List.filterMap_map]
  have h1 : w₁.filterMap (id ∘ (fun t : Fin 2 → Option T => t ⟨0, by decide⟩) ∘
      fun a => mkPair2 (some a) none) = w₁ := by
    induction w₁ with
    | nil => rfl
    | cons _ _ _ => simp [mkPair2]
  have h2 : w₂.filterMap (id ∘ (fun t : Fin 2 → Option T => t ⟨0, by decide⟩) ∘
      fun b => mkPair2 none (some b)) = [] := by
    induction w₂ with
    | nil => rfl
    | cons _ _ _ => simp [mkPair2]
  rw [h1, h2, List.append_nil]

/-- Track-`1` erasure of `embedTrack0 w₁ ++ embedTrack1 w₂` recovers `w₂`. -/
theorem filterMap_track1_embed {T : Type*} (w₁ w₂ : List T) :
    ((embedTrack0 w₁ ++ embedTrack1 w₂).map fun t => t ⟨1, by decide⟩).filterMap id = w₂ := by
  simp only [embedTrack0, embedTrack1, List.map_append, List.map_map, List.filterMap_append,
    List.filterMap_map]
  have h1 : w₁.filterMap (id ∘ (fun t : Fin 2 → Option T => t ⟨1, by decide⟩) ∘
      fun a => mkPair2 (some a) none) = [] := by
    induction w₁ with
    | nil => rfl
    | cons _ _ _ => simp [mkPair2]
  have h2 : w₂.filterMap (id ∘ (fun t : Fin 2 → Option T => t ⟨1, by decide⟩) ∘
      fun b => mkPair2 none (some b)) = w₂ := by
    induction w₂ with
    | nil => rfl
    | cons _ _ _ => simp [mkPair2]
  rw [h1, h2, List.nil_append]

/-- Erasing padding from track `0` and track `1` of `wordAssignment 2 [wP₁, wP₂]` recovers the
unpadded words `wP₁.filterMap id` and `wP₂.filterMap id`. -/
theorem filterMap_wordAssignment2 {T : Type*} (wP₁ wP₂ : List (Option T)) :
    ((wordAssignment 2 [wP₁, wP₂]).map fun t => t ⟨0, by decide⟩).filterMap id =
      wP₁.filterMap id ∧
    ((wordAssignment 2 [wP₁, wP₂]).map fun t => t ⟨1, by decide⟩).filterMap id =
      wP₂.filterMap id := by
  have hmax : (([wP₁, wP₂].map List.length).max?.getD 0) = max wP₁.length wP₂.length := by
    simp
  have hrow : ∀ (row : List (Option T)) (m : ℕ), row.length ≤ m →
      ((List.range m).map fun i => row[i]?.getD none).filterMap id = row.filterMap id := by
    intro row m hle
    have hsplit : (List.range m).map (fun i => row[i]?.getD none) =
        row ++ List.replicate (m - row.length) none := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi₁ hi₂
        simp only [List.getElem_map, List.getElem_range]
        by_cases hlt : i < row.length
        · rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_append_left hlt]
        · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt), Option.getD_none,
            List.getElem_append_right (Nat.le_of_not_lt hlt), List.getElem_replicate]
    rw [hsplit]
    exact append_replicate_none_mem_padInsert (w := row.filterMap id) rfl (m - row.length)
  unfold wordAssignment
  rw [hmax]
  constructor
  · simpa [List.map_map] using hrow wP₁ (max wP₁.length wP₂.length) (le_max_left _ _)
  · simpa [List.map_map] using hrow wP₂ (max wP₁.length wP₂.length) (le_max_right _ _)

/-- Explicit padded witnesses for `embedTrack0 w₁ ++ embedTrack1 w₂`. -/
theorem wordAssignment2_embed {T : Type*} (w₁ w₂ : List T) :
    wordAssignment 2
      [w₁.map some ++ List.replicate w₂.length none,
       List.replicate w₁.length none ++ w₂.map some] =
      embedTrack0 w₁ ++ embedTrack1 w₂ := by
  set wP₁ := w₁.map some ++ List.replicate w₂.length none
  set wP₂ := List.replicate w₁.length none ++ w₂.map some
  have hl1 : wP₁.length = w₁.length + w₂.length := by simp [wP₁]
  have hl2 : wP₂.length = w₁.length + w₂.length := by simp [wP₂]
  unfold wordAssignment
  have hmax : (([wP₁, wP₂].map List.length).max?.getD 0) = w₁.length + w₂.length := by
    simp [hl1, hl2]
  rw [hmax]
  apply List.ext_getElem
  · simp [embedTrack0, embedTrack1]
  · intro i hi₁ hi₂
    simp only [List.getElem_map, List.getElem_range]
    funext j
    have hi : i < w₁.length + w₂.length := by simpa using hi₁
    have hle1 : (embedTrack0 w₁).length = w₁.length := by simp [embedTrack0]
    have hle2 : (embedTrack1 w₂).length = w₂.length := by simp [embedTrack1]
    have hget : ∀ hlt : i < w₁.length, (embedTrack0 w₁ ++ embedTrack1 w₂)[i]'(by omega) =
        mkPair2 (some w₁[i]) none := fun hlt => by
      rw [List.getElem_append_left (by omega)]; simp [embedTrack0]
    have hget2 : ∀ hge : ¬ i < w₁.length, (embedTrack0 w₁ ++ embedTrack1 w₂)[i]'(by omega) =
        mkPair2 none (some (w₂[i - w₁.length]'(by omega))) := fun hge => by
      rw [List.getElem_append_right (by omega)]; simp [embedTrack1, hle1]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, List.getElem?_cons_zero, Option.getD_some,
        List.getElem?_eq_getElem (by omega : i < wP₁.length)]
      by_cases hlt : i < w₁.length
      · rw [hget hlt]; simp only [wP₁]; rw [List.getElem_append_left (by simpa using hlt)]; simp [mkPair2]
      · rw [hget2 hlt]; simp only [wP₁]; rw [List.getElem_append_right (by simp; omega)]; simp [mkPair2]
    · simp only [Fin.mk_one, Fin.isValue, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, List.getElem?_eq_getElem (by omega : i < wP₂.length)]
      by_cases hlt : i < w₁.length
      · rw [hget hlt]; simp only [wP₂]; rw [List.getElem_append_left (by simpa using hlt)]; simp [mkPair2]
      · rw [hget2 hlt]; simp only [wP₂]; rw [List.getElem_append_right (by simp; omega)]; simp [mkPair2]

/-- Lifts a `GreibCFG` symbol by mapping nonterminals with `fN` and terminals with `fT`. -/
def mapSym {N₁ N₂ T₁ T₂ : Type} (fN : N₁ → N₂) (fT : T₁ → T₂) : Sym N₁ T₁ → Sym N₂ T₂
  | Sym.nt A => Sym.nt (fN A)
  | Sym.tm a => Sym.tm (fT a)

/-- Lifts a `GreibCFG` rule by mapping nonterminals with `fN` and terminals with `fT`. -/
def mapRule {N₁ N₂ T₁ T₂ : Type} (fN : N₁ → N₂) (fT : T₁ → T₂) (r : Rule N₁ T₁) : Rule N₂ T₂ :=
  ⟨fN r.lhs, r.rhs.map (mapSym fN fT)⟩

/-- **Track-Concatenation Grammar (`pairConcatCFG G₁ G₂`):**
Generates `{ embedTrack0 w₁ ++ embedTrack1 w₂ | w₁ ∈ lang G₁ ∧ w₂ ∈ lang G₂ }`. -/
def pairConcatCFG {N₁ N₂ T : Type} (G₁ : GreibCFG N₁ T) (G₂ : GreibCFG N₂ T) :
    GreibCFG (Option (N₁ ⊕ N₂)) (Fin 2 → Option T) where
  start := none
  rules :=
    ⟨none, [Sym.nt (some (Sum.inl G₁.start)), Sym.nt (some (Sum.inr G₂.start))]⟩ ::
    (G₁.rules.map (mapRule (fun A => some (Sum.inl A)) (fun a => mkPair2 (some a) none)) ++
     G₂.rules.map (mapRule (fun B => some (Sum.inr B)) (fun b => mkPair2 none (some b))))

private theorem yieldsN_pairConcat_left {N₁ N₂ T : Type} (G₁ : GreibCFG N₁ T) (G₂ : GreibCFG N₂ T) :
    ∀ {k : ℕ} {γ : List (Sym N₁ T)} {w : List T},
      YieldsN G₁ k γ w →
      YieldsN (pairConcatCFG G₁ G₂) k
        (γ.map (mapSym (fun A => some (Sum.inl A)) (fun a => mkPair2 (some a) none)))
        (embedTrack0 w)
  | _, _, _, .nil => .nil
  | _, _, _, .cons_tm a h => .cons_tm _ (yieldsN_pairConcat_left G₁ G₂ h)
  | _, _, _, .cons_nt (r := r) hr h₁ h₂ => by
    have hr' : mapRule (fun A => some (Sum.inl A)) (fun a => mkPair2 (some a) none) r ∈
        (pairConcatCFG G₁ G₂).rules := by
      simp only [pairConcatCFG, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inl ⟨r, hr, rfl⟩)
    have hstep := YieldsN.cons_nt hr'
      (yieldsN_pairConcat_left G₁ G₂ h₁) (yieldsN_pairConcat_left G₁ G₂ h₂)
    simpa [mapRule, mapSym, embedTrack0, List.map_append] using hstep

private theorem yieldsN_pairConcat_right {N₁ N₂ T : Type} (G₁ : GreibCFG N₁ T) (G₂ : GreibCFG N₂ T) :
    ∀ {k : ℕ} {γ : List (Sym N₂ T)} {w : List T},
      YieldsN G₂ k γ w →
      YieldsN (pairConcatCFG G₁ G₂) k
        (γ.map (mapSym (fun B => some (Sum.inr B)) (fun b => mkPair2 none (some b))))
        (embedTrack1 w)
  | _, _, _, .nil => .nil
  | _, _, _, .cons_tm b h => .cons_tm _ (yieldsN_pairConcat_right G₁ G₂ h)
  | _, _, _, .cons_nt (r := r) hr h₁ h₂ => by
    have hr' : mapRule (fun B => some (Sum.inr B)) (fun b => mkPair2 none (some b)) r ∈
        (pairConcatCFG G₁ G₂).rules := by
      simp only [pairConcatCFG, List.mem_cons, List.mem_append, List.mem_map]
      exact Or.inr (Or.inr ⟨r, hr, rfl⟩)
    have hstep := YieldsN.cons_nt hr'
      (yieldsN_pairConcat_right G₁ G₂ h₁) (yieldsN_pairConcat_right G₁ G₂ h₂)
    simpa [mapRule, mapSym, embedTrack1, List.map_append] using hstep

private theorem yieldsN_pairConcat_left_inv {N₁ N₂ T : Type}
    (G₁ : GreibCFG N₁ T) (G₂ : GreibCFG N₂ T) :
    ∀ {k : ℕ} {δ : List (Sym (Option (N₁ ⊕ N₂)) (Fin 2 → Option T))} {z : List (Fin 2 → Option T)},
      YieldsN (pairConcatCFG G₁ G₂) k δ z →
      ∀ γ : List (Sym N₁ T),
        δ = γ.map (mapSym (fun A => some (Sum.inl A)) (fun a => mkPair2 (some a) none)) →
        ∃ w : List T, z = embedTrack0 w ∧ YieldsN G₁ k γ w := by
  intro k δ z hy
  induction hy with
  | nil => intro γ hγ; cases γ with | nil => exact ⟨[], rfl, .nil⟩ | cons _ _ => simp at hγ
  | cons_tm t _ ih =>
    intro γ hγ
    match γ with
    | [] | Sym.nt _ :: _ => simp [mapSym] at hγ
    | Sym.tm a :: γ' =>
      simp only [List.map_cons, mapSym, List.cons.injEq, Sym.tm.injEq] at hγ
      obtain ⟨rfl, rfl⟩ := hγ; obtain ⟨w', rfl, hw'⟩ := ih γ' rfl
      exact ⟨a :: w', rfl, .cons_tm a hw'⟩
  | cons_nt hr _ _ ih₁ ih₂ =>
    intro γ hγ
    match γ with
    | [] | Sym.tm _ :: _ => simp [mapSym] at hγ
    | Sym.nt A :: γ' =>
      simp only [List.map_cons, mapSym, List.cons.injEq, Sym.nt.injEq] at hγ
      obtain ⟨hlhs, hγ'⟩ := hγ
      simp only [pairConcatCFG, List.mem_cons, List.mem_append, List.mem_map] at hr
      rcases hr with rfl | ⟨r₁, hr₁, rfl⟩ | ⟨r₂, _, rfl⟩
      · cases hlhs
      · simp only [mapRule, Option.some.injEq, Sum.inl.injEq] at hlhs; subst hlhs
        obtain ⟨w₁, rfl, hw₁⟩ := ih₁ r₁.rhs rfl; obtain ⟨w₂, rfl, hw₂⟩ := ih₂ γ' hγ'
        exact ⟨w₁ ++ w₂, by simp [embedTrack0], .cons_nt hr₁ hw₁ hw₂⟩
      · cases hlhs

private theorem yieldsN_pairConcat_right_inv {N₁ N₂ T : Type}
    (G₁ : GreibCFG N₁ T) (G₂ : GreibCFG N₂ T) :
    ∀ {k : ℕ} {δ : List (Sym (Option (N₁ ⊕ N₂)) (Fin 2 → Option T))} {z : List (Fin 2 → Option T)},
      YieldsN (pairConcatCFG G₁ G₂) k δ z →
      ∀ γ : List (Sym N₂ T),
        δ = γ.map (mapSym (fun B => some (Sum.inr B)) (fun b => mkPair2 none (some b))) →
        ∃ w : List T, z = embedTrack1 w ∧ YieldsN G₂ k γ w := by
  intro k δ z hy
  induction hy with
  | nil => intro γ hγ; cases γ with | nil => exact ⟨[], rfl, .nil⟩ | cons _ _ => simp at hγ
  | cons_tm t _ ih =>
    intro γ hγ
    match γ with
    | [] | Sym.nt _ :: _ => simp [mapSym] at hγ
    | Sym.tm b :: γ' =>
      simp only [List.map_cons, mapSym, List.cons.injEq, Sym.tm.injEq] at hγ
      obtain ⟨rfl, rfl⟩ := hγ; obtain ⟨w', rfl, hw'⟩ := ih γ' rfl
      exact ⟨b :: w', rfl, .cons_tm b hw'⟩
  | cons_nt hr _ _ ih₁ ih₂ =>
    intro γ hγ
    match γ with
    | [] | Sym.tm _ :: _ => simp [mapSym] at hγ
    | Sym.nt B :: γ' =>
      simp only [List.map_cons, mapSym, List.cons.injEq, Sym.nt.injEq] at hγ
      obtain ⟨hlhs, hγ'⟩ := hγ
      simp only [pairConcatCFG, List.mem_cons, List.mem_append, List.mem_map] at hr
      rcases hr with rfl | ⟨r₁, _, rfl⟩ | ⟨r₂, hr₂, rfl⟩
      · cases hlhs
      · cases hlhs
      · simp only [mapRule, Option.some.injEq, Sum.inr.injEq] at hlhs; subst hlhs
        obtain ⟨w₁, rfl, hw₁⟩ := ih₁ r₂.rhs rfl; obtain ⟨w₂, rfl, hw₂⟩ := ih₂ γ' hγ'
        exact ⟨w₁ ++ w₂, by simp [embedTrack1], .cons_nt hr₂ hw₁ hw₂⟩

/-- Exact language characterization of `pairConcatCFG G₁ G₂`. -/
theorem mem_pairConcatCFG_lang_iff {N₁ N₂ T : Type} (G₁ : GreibCFG N₁ T) (G₂ : GreibCFG N₂ T)
    (z : List (Fin 2 → Option T)) :
    z ∈ lang (pairConcatCFG G₁ G₂) ↔
      ∃ w₁ ∈ lang G₁, ∃ w₂ ∈ lang G₂, z = embedTrack0 w₁ ++ embedTrack1 w₂ := by
  rw [mem_lang_iff_yields]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨r, k₁, k₂, z₁, z₂, hr, hlhs, _, rfl, hy₁, hy₂⟩ := yieldsN_cons_nt_iff.mp hk
    obtain ⟨rfl, rfl⟩ := yieldsN_nil_iff.mp hy₂
    rw [List.append_nil]
    simp only [pairConcatCFG, List.mem_cons, List.mem_append, List.mem_map] at hr
    rcases hr with hstart | ⟨r₁, _, hmap⟩ | ⟨r₂, _, hmap⟩
    · have hrhs : r.rhs = [Sym.nt (some (Sum.inl G₁.start)),
          Sym.nt (some (Sum.inr G₂.start))] := by
        rw [hstart]
      rw [hrhs] at hy₁
      obtain ⟨j₁, j₂, u₁, u₂, _, rfl, hu₁, hu₂⟩ :=
        (yieldsN_append_iff (α := [Sym.nt (some (Sum.inl G₁.start))])
          (β := [Sym.nt (some (Sum.inr G₂.start))])).mp hy₁
      obtain ⟨w₁, rfl, hw₁⟩ := yieldsN_pairConcat_left_inv G₁ G₂ hu₁ [Sym.nt G₁.start] rfl
      obtain ⟨w₂, rfl, hw₂⟩ := yieldsN_pairConcat_right_inv G₁ G₂ hu₂ [Sym.nt G₂.start] rfl
      exact ⟨w₁, mem_lang_iff_yields.mpr ⟨j₁, hw₁⟩, w₂, mem_lang_iff_yields.mpr ⟨j₂, hw₂⟩, rfl⟩
    · rw [← hmap] at hlhs; cases hlhs
    · rw [← hmap] at hlhs; cases hlhs
  · rintro ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    obtain ⟨k₁, hk₁⟩ := mem_lang_iff_yields.mp hw₁
    obtain ⟨k₂, hk₂⟩ := mem_lang_iff_yields.mp hw₂
    have h1 := yieldsN_pairConcat_left G₁ G₂ hk₁
    have h2 := yieldsN_pairConcat_right G₁ G₂ hk₂
    have hpair : YieldsN (pairConcatCFG G₁ G₂) (k₁ + k₂)
        [Sym.nt (some (Sum.inl G₁.start)), Sym.nt (some (Sum.inr G₂.start))]
        (embedTrack0 w₁ ++ embedTrack1 w₂) :=
      (yieldsN_append_iff (α := [Sym.nt (some (Sum.inl G₁.start))])
        (β := [Sym.nt (some (Sum.inr G₂.start))])).mpr ⟨k₁, k₂, _, _, rfl, rfl, h1, h2⟩
    have hr0 : (⟨none, [Sym.nt (some (Sum.inl G₁.start)),
        Sym.nt (some (Sum.inr G₂.start))]⟩ :
        Rule (Option (N₁ ⊕ N₂)) (Fin 2 → Option T)) ∈ (pairConcatCFG G₁ G₂).rules :=
      List.mem_cons_self ..
    exact ⟨k₁ + k₂ + 0 + 1, by
      simpa [pairConcatCFG] using YieldsN.cons_nt hr0 hpair .nil⟩

/-- Builds a `2`-variable CFHG with quantifier pair `(q₀, q₁)` over `pairConcatCFG G₁ G₂`. -/
def pairCFHG {N₁ N₂ T : Type} [DecidableEq N₁] [DecidableEq N₂] [DecidableEq T]
    (q₀ q₁ : Bool) (G₁ : GreibCFG N₁ T) (G₂ : GreibCFG N₂ T) : CFHG T where
  k := 2
  quants := fun i => if i.val = 0 then q₀ else q₁
  hat := greibToMathlib (pairConcatCFG G₁ G₂)

/-- Helper: exact padded-pair membership in `(pairCFHG q₀ q₁ G₁ G₂).hat.language`. -/
private theorem pairCFHG_wordAssignment_iff {N₁ N₂ T : Type}
    [DecidableEq N₁] [DecidableEq N₂] [DecidableEq T]
    (q₀ q₁ : Bool) (G₁ : GreibCFG N₁ T) (G₂ : GreibCFG N₂ T) (w₁ w₂ : List T) :
    (∃ wP₁ ∈ padInsert w₁, ∃ wP₂ ∈ padInsert w₂,
      wordAssignment 2 [wP₁, wP₂] ∈ (pairCFHG q₀ q₁ G₁ G₂).hat.language) ↔
    w₁ ∈ lang G₁ ∧ w₂ ∈ lang G₂ := by
  have hlang : (pairCFHG q₀ q₁ G₁ G₂).hat.language = lang (pairConcatCFG G₁ G₂) :=
    (greib_lang_eq_mathlib (pairConcatCFG G₁ G₂)).symm
  rw [hlang]
  constructor
  · rintro ⟨wP₁, hwP₁, wP₂, hwP₂, hmem⟩
    obtain ⟨u₁, hu₁, u₂, hu₂, heq⟩ := (mem_pairConcatCFG_lang_iff G₁ G₂ _).mp hmem
    have hfilt := filterMap_wordAssignment2 wP₁ wP₂
    rw [heq, filterMap_track0_embed, filterMap_track1_embed] at hfilt
    have e1 : u₁ = w₁ := hfilt.1.trans hwP₁
    have e2 : u₂ = w₂ := hfilt.2.trans hwP₂
    subst e1; subst e2
    exact ⟨hu₁, hu₂⟩
  · rintro ⟨h1, h2⟩
    refine ⟨w₁.map some ++ List.replicate w₂.length none,
      append_replicate_none_mem_padInsert (map_some_mem_padInsert w₁) _,
      List.replicate w₁.length none ++ w₂.map some,
      prepend_replicate_none_mem_padInsert (map_some_mem_padInsert w₂) _, ?_⟩
    rw [wordAssignment2_embed]
    exact (mem_pairConcatCFG_lang_iff G₁ G₂ _).mpr ⟨w₁, h1, w₂, h2, rfl⟩

/-- **Exact `∀∃` CFHG ↔ CFG Intersection Equivalence:**
The `∀∃` CFHG `pairCFHG false true G₁ G₂` has nonempty hyperlanguage if and only if
`lang G₁ ∩ lang G₂` is nonempty. -/
theorem forallExistsPair_nonempty_iff {N₁ N₂ T : Type}
    [DecidableEq N₁] [DecidableEq N₂] [DecidableEq T]
    (G₁ : GreibCFG N₁ T) (G₂ : GreibCFG N₂ T) :
    IsForallExists (pairCFHG false true G₁ G₂) ∧
    ((hyperlanguage (pairCFHG false true G₁ G₂)).Nonempty ↔ (lang G₁ ∩ lang G₂).Nonempty) := by
  have hof : List.ofFn (pairCFHG false true G₁ G₂).quants = [false, true] := by
    simp [pairCFHG, List.ofFn_succ]
  refine ⟨⟨rfl, hof⟩, ?_⟩
  constructor
  · rintro ⟨L, ⟨x₀, hx₀⟩, hder⟩
    unfold derives at hder
    rw [hof] at hder
    simp only [sat, List.nil_append, List.singleton_append, hatLanguage] at hder
    obtain ⟨wP₁, hwP₁, y₀, hy₀, wP₂, hwP₂, hmem1⟩ := hder x₀ hx₀
    have hy₀_in2 : y₀ ∈ lang G₂ :=
      ((pairCFHG_wordAssignment_iff false true G₁ G₂ x₀ y₀).mp
        ⟨wP₁, hwP₁, wP₂, hwP₂, hmem1⟩).2
    obtain ⟨wP₃, hwP₃, z₀, _, wP₄, hwP₄, hmem2⟩ := hder y₀ hy₀
    have hy₀_in1 : y₀ ∈ lang G₁ :=
      ((pairCFHG_wordAssignment_iff false true G₁ G₂ y₀ z₀).mp
        ⟨wP₃, hwP₃, wP₄, hwP₄, hmem2⟩).1
    exact ⟨y₀, hy₀_in1, hy₀_in2⟩
  · rintro ⟨w, hw1, hw2⟩
    refine ⟨{w}, ⟨w, rfl⟩, ?_⟩
    unfold derives
    rw [hof]
    simp only [sat, List.nil_append, List.singleton_append, hatLanguage]
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    obtain ⟨wP₁, hwP₁, wP₂, hwP₂, hmem⟩ :=
      (pairCFHG_wordAssignment_iff false true G₁ G₂ w w).mpr ⟨hw1, hw2⟩
    exact ⟨wP₁, hwP₁, w, rfl, wP₂, hwP₂, hmem⟩

/-- **Exact `∃∀` CFHG ↔ CFG Intersection Equivalence:**
The `∃∀` CFHG `pairCFHG true false G₁ G₂` has nonempty hyperlanguage if and only if
`lang G₁ ∩ lang G₂` is nonempty. -/
theorem existsForallPair_nonempty_iff {N₁ N₂ T : Type}
    [DecidableEq N₁] [DecidableEq N₂] [DecidableEq T]
    (G₁ : GreibCFG N₁ T) (G₂ : GreibCFG N₂ T) :
    IsExistsForall (pairCFHG true false G₁ G₂) ∧
    ((hyperlanguage (pairCFHG true false G₁ G₂)).Nonempty ↔ (lang G₁ ∩ lang G₂).Nonempty) := by
  have hof : List.ofFn (pairCFHG true false G₁ G₂).quants = [true, false] := by
    simp [pairCFHG, List.ofFn_succ]
  refine ⟨⟨rfl, hof⟩, ?_⟩
  constructor
  · rintro ⟨L, _, hder⟩
    unfold derives at hder
    rw [hof] at hder
    simp only [sat, List.nil_append, List.singleton_append, hatLanguage] at hder
    obtain ⟨x₀, hx₀, wP₁, hwP₁, hall⟩ := hder
    obtain ⟨wP₂, hwP₂, hmem⟩ := hall x₀ hx₀
    exact ⟨x₀, (pairCFHG_wordAssignment_iff true false G₁ G₂ x₀ x₀).mp
      ⟨wP₁, hwP₁, wP₂, hwP₂, hmem⟩⟩
  · rintro ⟨w, hw1, hw2⟩
    refine ⟨{w}, ⟨w, rfl⟩, ?_⟩
    unfold derives
    rw [hof]
    simp only [sat, List.nil_append, List.singleton_append, hatLanguage]
    obtain ⟨wP₁, hwP₁, wP₂, hwP₂, hmem⟩ :=
      (pairCFHG_wordAssignment_iff true false G₁ G₂ w w).mpr ⟨hw1, hw2⟩
    refine ⟨w, rfl, wP₁, hwP₁, fun y hy => ?_⟩
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨wP₂, hwP₂, hmem⟩

/-! ### 5A. Post `2`-Tag Alternating-Reversal CFG Intersection Reduction -/

/-- Splits a word over `Option ℕ` at every separator `none`, returning a nonempty list of
natural-number segments. -/
def splitSep : List (Option ℕ) → List (List ℕ)
  | [] => [[]]
  | none :: rest => [] :: splitSep rest
  | some c :: rest =>
    match splitSep rest with
    | [] => [[c]]
    | s :: ss => (c :: s) :: ss

/-- `splitSep z` is always nonempty. -/
theorem splitSep_ne_nil : ∀ z : List (Option ℕ), splitSep z ≠ []
  | [] => by simp [splitSep]
  | none :: _ => by simp [splitSep]
  | some c :: rest => by
    unfold splitSep
    cases splitSep rest <;> simp

/-- `splitSep` on a separator-free word `s.map some` returns `[s]`. -/
@[simp] theorem splitSep_map_some : ∀ s : List ℕ, splitSep (s.map some) = [s]
  | [] => rfl
  | c :: cs => by simp [splitSep, splitSep_map_some cs]

/-- Key algebraic law: `splitSep (u ++ none :: v) = splitSep u ++ splitSep v`. -/
theorem splitSep_append_none : ∀ (u v : List (Option ℕ)),
    splitSep (u ++ none :: v) = splitSep u ++ splitSep v
  | [], v => rfl
  | none :: u, v => by simp [splitSep, splitSep_append_none u v]
  | some c :: u, v => by
    simp only [List.cons_append, splitSep, splitSep_append_none u v]
    cases h : splitSep u with
    | nil => exact absurd h (splitSep_ne_nil u)
    | cons s ss => rfl

/-- Joins a list of segments using separator `none`. -/
def joinSep : List (List ℕ) → List (Option ℕ)
  | [] => []
  | [s] => s.map some
  | s :: t :: rest => s.map some ++ none :: joinSep (t :: rest)

/-- `splitSep (joinSep (s :: ss)) = s :: ss`. -/
theorem splitSep_joinSep : ∀ (s : List ℕ) (ss : List (List ℕ)),
    splitSep (joinSep (s :: ss)) = s :: ss
  | s, [] => by simp [joinSep]
  | s, t :: rest => by
    simp only [joinSep, splitSep_append_none, splitSep_map_some, List.singleton_append]
    exact congrArg (s :: ·) (splitSep_joinSep t rest)

/-- Helper: every element of a list is `≤ foldl max 0`. -/
def maxListNat (l : List ℕ) : ℕ := l.foldl max 0

private theorem le_foldl_max : ∀ (l : List ℕ) (init x : ℕ),
    (x ≤ init ∨ x ∈ l) → x ≤ l.foldl max init
  | [], init, x, h => by
    rcases h with hle | hmem
    · exact hle
    · cases hmem
  | a :: l, init, x, h => by
    simp only [List.foldl_cons]
    apply le_foldl_max l (max init a) x
    rcases h with hle | hmem
    · exact Or.inl (le_trans hle (le_max_left _ _))
    · rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact Or.inl (le_max_right _ _)
      · exact Or.inr hmem'

/-- Finite alphabet bound `B` strictly exceeding all symbols in `T.prod` and `5`. -/
def tagAlphabetBound (T : TagSystem 2) : ℕ :=
  max (maxListNat (T.prod.map maxListNat)) 5 + 1

/-- Every symbol emitted by `tagRule T a` is strictly below `tagAlphabetBound T`. -/
theorem tagRule_lt_bound (T : TagSystem 2) (a c : ℕ) (hc : c ∈ tagRule T a) :
    c < tagAlphabetBound T := by
  unfold tagRule at hc
  cases hget : T.prod[a]? with
  | none => rw [hget] at hc; cases hc
  | some row =>
    rw [hget, Option.getD_some] at hc
    have h1 : c ≤ maxListNat row := le_foldl_max row 0 c (Or.inr hc)
    have hrow_mem : row ∈ T.prod := List.mem_of_getElem? hget
    have h2 : maxListNat row ≤ maxListNat (T.prod.map maxListNat) :=
      le_foldl_max _ 0 _ (Or.inr (List.mem_map.mpr ⟨row, hrow_mem, rfl⟩))
    unfold tagAlphabetBound
    omega

/-- Nonterminals of the even-step / halting CFG `tagEvenCFG T B`, encoded into `ℕ`:
- `0` = `start`
- `1` = `fwd`
- `2` = `fwdHalted`
- `3` = `halted`
- `4 + a` = `midFwd a` (for `a < B`). -/
def tagEvenCFG (T : TagSystem 2) (B : ℕ) : GreibCFG ℕ (Option ℕ) where
  start := 0
  rules :=
    [⟨0, [Sym.nt 1, Sym.tm none, Sym.nt 0]⟩,
     ⟨0, [Sym.nt 2]⟩,
     ⟨0, [Sym.nt 3]⟩,
     ⟨3, []⟩] ++
    ((List.range B).map fun c => ⟨3, [Sym.tm (some c)]⟩) ++
    ((List.range B).flatMap fun a =>
      (List.range B).map fun b =>
        ⟨1, [Sym.tm (some a), Sym.tm (some b), Sym.nt (4 + a)]⟩) ++
    ((List.range B).flatMap fun a =>
      ⟨4 + a, Sym.tm none :: (tagRule T a).reverse.map (fun x => Sym.tm (some x))⟩ ::
      ((List.range B).map fun c =>
        ⟨4 + a, [Sym.tm (some c), Sym.nt (4 + a), Sym.tm (some c)]⟩)) ++
    ((List.range B).flatMap fun a =>
      if (tagRule T a).length < 2 then
        ((List.range B).map fun b =>
          ⟨2, [Sym.tm (some a), Sym.tm (some b), Sym.tm none] ++
            (tagRule T a).reverse.map (fun x => Sym.tm (some x))⟩) ++
        (if (tagRule T a).isEmpty then
          (List.range B).flatMap fun b =>
            (List.range B).map fun c =>
              ⟨2, [Sym.tm (some a), Sym.tm (some b), Sym.tm (some c), Sym.tm none,
                Sym.tm (some c)]⟩
        else [])
      else [])

/-- Helper rules for `tagOddCFG T B w₀` that depend ONLY on `T` and `B` (independent of `w₀`):
- `1` = `tail`
- `2` = `rev`
- `3` = `anyWord`
- `4 + a` = `midRev a` (for `a < B`). -/
def tagOddBaseRules (T : TagSystem 2) (B : ℕ) : List (Rule ℕ (Option ℕ)) :=
  [⟨1, [Sym.nt 2, Sym.tm none, Sym.nt 1]⟩,
   ⟨1, [Sym.nt 2]⟩,
   ⟨1, [Sym.nt 3]⟩,
   ⟨3, []⟩] ++
  ((List.range B).map fun c => ⟨3, [Sym.tm (some c), Sym.nt 3]⟩) ++
  ((List.range B).map fun a =>
    ⟨2, Sym.nt (4 + a) :: (tagRule T a).map (fun x => Sym.tm (some x))⟩) ++
  ((List.range B).flatMap fun a =>
    ((List.range B).map fun c =>
      ⟨4 + a, [Sym.tm (some c), Sym.nt (4 + a), Sym.tm (some c)]⟩) ++
    ((List.range B).map fun b =>
      ⟨4 + a, [Sym.tm (some b), Sym.tm (some a), Sym.tm none]⟩))

/-- The odd-step / initial-word CFG `tagOddCFG T B w₀`: only its two start rules (`lhs = 0`)
depend on `w₀`; all remaining rules are the fixed constant list `tagOddBaseRules T B`. -/
def tagOddCFG (T : TagSystem 2) (B : ℕ) (w₀ : List ℕ) : GreibCFG ℕ (Option ℕ) where
  start := 0
  rules :=
    ⟨0, w₀.map (fun c => Sym.tm (some c))⟩ ::
    ⟨0, w₀.map (fun c => Sym.tm (some c)) ++ [Sym.tm none, Sym.nt 1]⟩ ::
    tagOddBaseRules T B

/-- Helper: yields from a pure-terminal string `l.map Sym.tm`. -/
private theorem yieldsN_map_tm_iff {N T : Type} (G : GreibCFG N T) :
    ∀ (l : List T) (k : ℕ) (w : List T),
      YieldsN G k (l.map Sym.tm) w ↔ k = 0 ∧ w = l
  | [], k, w => by
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact .nil
  | a :: l, k, w => by
    constructor
    · intro h
      obtain ⟨w', rfl, h'⟩ := yieldsN_cons_tm_iff.mp h
      obtain ⟨rfl, rfl⟩ := (yieldsN_map_tm_iff G l k w').mp h'
      exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩
      exact .cons_tm a ((yieldsN_map_tm_iff G l 0 l).mpr ⟨rfl, rfl⟩)

/-- Helper: sound characterization of `tagEvenCFG T B` nonterminals by strong induction on
derivation step count `k`. -/
private theorem tagEvenCFG_sound (T : TagSystem 2) (B : ℕ) :
    ∀ (k : ℕ) (A : ℕ) (z : List (Option ℕ)),
      YieldsN (tagEvenCFG T B) k [Sym.nt A] z →
      (A = 3 → ∃ s : List ℕ, z = s.map some ∧ s.length < 2) ∧
      (∀ a, A = 4 + a → ∃ u : List ℕ,
        z = u.map some ++ none :: (tagRule T a).reverse.map some ++ u.reverse.map some) ∧
      (A = 1 → ∃ w w' : List ℕ, tagStep T w = some w' ∧
        z = w.map some ++ none :: w'.reverse.map some) ∧
      (A = 2 → ∃ w w' : List ℕ, tagStep T w = some w' ∧ w'.length < 2 ∧
        z = w.map some ++ none :: w'.reverse.map some) ∧
      (A = 0 →
        let segs := splitSep z
        (∀ j (hj : 2 * j + 1 < segs.length),
          tagStep T (segs[2 * j]'(by omega)) = some (segs[2 * j + 1]'(by omega)).reverse) ∧
        (segs[segs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil (splitSep_ne_nil z))
          Nat.zero_lt_one)).length < 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A z hy
    obtain ⟨r, k₁, k₂, z₁, z₂, hr, hAlhs, hk, rfl, hy₁, hy₂⟩ := yieldsN_cons_nt_iff.mp hy
    obtain ⟨rfl, rfl⟩ := yieldsN_nil_iff.mp hy₂
    have hlt : k₁ < k := by omega
    rw [List.append_nil]
    have hr_cases :
        r = ⟨0, [Sym.nt 1, Sym.tm none, Sym.nt 0]⟩ ∨
        r = ⟨0, [Sym.nt 2]⟩ ∨
        r = ⟨0, [Sym.nt 3]⟩ ∨
        r = ⟨3, []⟩ ∨
        (∃ c < B, r = ⟨3, [Sym.tm (some c)]⟩) ∨
        (∃ a < B, ∃ b < B, r = ⟨1, [Sym.tm (some a), Sym.tm (some b), Sym.nt (4 + a)]⟩) ∨
        (∃ a < B, r = ⟨4 + a, Sym.tm none :: (tagRule T a).reverse.map (fun x => Sym.tm (some x))⟩) ∨
        (∃ a < B, ∃ c < B, r = ⟨4 + a, [Sym.tm (some c), Sym.nt (4 + a), Sym.tm (some c)]⟩) ∨
        (∃ a < B, ∃ b < B, (tagRule T a).length < 2 ∧
          r = ⟨2, [Sym.tm (some a), Sym.tm (some b), Sym.tm none] ++
            (tagRule T a).reverse.map (fun x => Sym.tm (some x))⟩) ∨
        (∃ a < B, ∃ b < B, ∃ c < B, (tagRule T a).length < 2 ∧ (tagRule T a).isEmpty = true ∧
          r = ⟨2, [Sym.tm (some a), Sym.tm (some b), Sym.tm (some c), Sym.tm none,
            Sym.tm (some c)]⟩) := by
      simp only [tagEvenCFG, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range, List.mem_flatMap, or_assoc] at hr
      rcases hr with h0 | h1 | h2 | h3 | ⟨c, hc, rfl⟩ | ⟨a, ha, b, hb, rfl⟩ |
          ⟨a, ha, rfl | ⟨c, hc, rfl⟩⟩ | ⟨a, ha, hr'⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, b, hb, rfl⟩)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, c, hc, rfl⟩)))))))
      · split_ifs at hr' with hlen hempty
        · rcases List.mem_append.mp hr' with h1' | h2'
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h1'; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨a, ha, b, List.mem_range.mp hb, hlen, rfl⟩
          · obtain ⟨b, hb, h2''⟩ := List.mem_flatMap.mp h2'; obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h2''
            exact Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr ⟨a, ha, b, List.mem_range.mp hb, c, List.mem_range.mp hc, hlen, hempty, rfl⟩
        · rcases List.mem_append.mp hr' with h1' | h2'
          · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h1'; exact Or.inr <| Or.inr <| Or.inr <| Or.inr <|
              Or.inr <| Or.inr <| Or.inr <| Or.inr <| Or.inl ⟨a, ha, b, List.mem_range.mp hb, hlen, rfl⟩
          · cases h2'
        · cases hr'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hA; subst hA
      rcases hr_cases with rfl | rfl | rfl | rfl | ⟨c, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩
      all_goals try (dsimp at hAlhs; omega)
      · obtain ⟨rfl, rfl⟩ := yieldsN_nil_iff.mp hy₁
        exact ⟨[], rfl, by simp⟩
      · obtain ⟨z', rfl, hz'⟩ := yieldsN_cons_tm_iff.mp hy₁
        obtain ⟨rfl, rfl⟩ := yieldsN_nil_iff.mp hz'
        exact ⟨[c], rfl, by simp⟩
    · intro a hA; subst hA
      rcases hr_cases with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨a', _, rfl⟩ | ⟨a', _, c, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩
      all_goals try (dsimp at hAlhs; omega)
      · have haEq : a' = a := by dsimp at hAlhs; omega
        subst a'
        obtain ⟨z', rfl, hz'⟩ := yieldsN_cons_tm_iff.mp hy₁
        have hm := (yieldsN_map_tm_iff (tagEvenCFG T B)
          ((tagRule T a).reverse.map some) k₁ z').mp (by simpa [List.map_map, Function.comp_def] using hz')
        exact ⟨[], by simp [hm.2]⟩
      · have haEq : a' = a := by dsimp at hAlhs; omega
        subst a'
        obtain ⟨z', rfl, hz'⟩ := yieldsN_cons_tm_iff.mp hy₁
        obtain ⟨j₁, j₂, u₁, u₂, hj, rfl, hu₁, hu₂⟩ :=
          (yieldsN_append_iff (α := [Sym.nt (4 + a)]) (β := [Sym.tm (some c)])).mp hz'
        obtain ⟨u₃, rfl, hu₃⟩ := yieldsN_cons_tm_iff.mp hu₂
        obtain ⟨rfl, rfl⟩ := yieldsN_nil_iff.mp hu₃
        obtain ⟨u, rfl⟩ := (ih j₁ (by omega) (4 + a) u₁ hu₁).2.1 a rfl
        refine ⟨c :: u, ?_⟩
        simp [List.append_assoc]
    · intro hA; subst hA
      rcases hr_cases with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨a, _, b, _, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩
      all_goals try (dsimp at hAlhs; omega)
      obtain ⟨z', rfl, hz'⟩ := yieldsN_cons_tm_iff.mp hy₁
      obtain ⟨z'', rfl, hz''⟩ := yieldsN_cons_tm_iff.mp hz'
      obtain ⟨u, rfl⟩ := (ih k₁ hlt (4 + a) z'' hz'').2.1 a rfl
      refine ⟨a :: b :: u, u ++ tagRule T a, tagStep2_cons_cons T a b u, ?_⟩
      simp [List.reverse_append, List.append_assoc]
    · intro hA; subst hA
      rcases hr_cases with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨a, _, b, _, hlen, rfl⟩ |
          ⟨a, _, b, _, c, _, _, hempty, rfl⟩
      all_goals try (dsimp at hAlhs; omega)
      · have hm := (yieldsN_map_tm_iff (tagEvenCFG T B)
          ([some a, some b, none] ++ (tagRule T a).reverse.map some) k₁ z₁).mp
          (by simpa [List.map_map, Function.comp_def] using hy₁)
        refine ⟨[a, b], tagRule T a, by simpa using tagStep2_cons_cons T a b [], hlen, ?_⟩
        simp [hm.2]
      · have hnil : tagRule T a = [] := List.isEmpty_iff.mp hempty
        have hm := (yieldsN_map_tm_iff (tagEvenCFG T B)
          [some a, some b, some c, none, some c] k₁ z₁).mp (by simpa using hy₁)
        refine ⟨[a, b, c], [c], by simpa [hnil] using tagStep2_cons_cons T a b [c], by simp, ?_⟩
        simp [hm.2]
    · intro hA; subst hA
      rcases hr_cases with rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
          ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩
      all_goals try (dsimp at hAlhs; omega)
      · obtain ⟨j₁, j₂, u₁, u₂, hj, rfl, hu₁, hu₂⟩ :=
          (yieldsN_append_iff (α := [Sym.nt 1]) (β := [Sym.tm none, Sym.nt 0])).mp hy₁
        obtain ⟨u₃, rfl, hu₃⟩ := yieldsN_cons_tm_iff.mp hu₂
        obtain ⟨w, w', hst, rfl⟩ := (ih j₁ (by omega) 1 u₁ hu₁).2.2.1 rfl
        obtain ⟨htail_step, htail_halt⟩ := (ih j₂ (by omega) 0 u₃ hu₃).2.2.2.2 rfl
        have hsplit : splitSep ((w.map some ++ none :: w'.reverse.map some) ++ none :: u₃) =
            w :: w'.reverse :: splitSep u₃ := by
          rw [splitSep_append_none, splitSep_append_none, splitSep_map_some, splitSep_map_some]; rfl
        dsimp only
        constructor
        · intro j hj'
          have h1 : (splitSep ((w.map some ++ none :: w'.reverse.map some) ++ none :: u₃))[2 * j]'(by omega) =
              (w :: w'.reverse :: splitSep u₃)[2 * j]'(by rw [← hsplit]; omega) := by simp only [hsplit]
          have h2 : (splitSep ((w.map some ++ none :: w'.reverse.map some) ++ none :: u₃))[2 * j + 1]'(by omega) =
              (w :: w'.reverse :: splitSep u₃)[2 * j + 1]'(by rw [← hsplit]; omega) := by simp only [hsplit]
          rw [h1, h2]
          cases j with
          | zero => simpa using hst
          | succ j' =>
            have hj'' : 2 * j' + 1 < (splitSep u₃).length := by rw [hsplit] at hj'; simp at hj'; omega
            simpa [Nat.mul_succ, Nat.add_assoc] using htail_step j' hj''
        · have hpos : 0 < (splitSep u₃).length := List.length_pos_of_ne_nil (splitSep_ne_nil u₃)
          let S := splitSep ((w.map some ++ none :: w'.reverse.map some) ++ none :: u₃)
          have hlast : S[S.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil (splitSep_ne_nil _))
              Nat.zero_lt_one) =
              (splitSep u₃)[(splitSep u₃).length - 1]'(Nat.sub_lt hpos Nat.zero_lt_one) := by
            have hidx : (w :: w'.reverse :: splitSep u₃).length - 1 = (splitSep u₃).length - 1 + 2 := by
              simp; omega
            simp only [S, hsplit, hidx, List.getElem_cons_succ]
          exact hlast ▸ htail_halt
      · obtain ⟨w, w', hst, hlen, rfl⟩ := (ih k₁ hlt 2 z₁ hy₁).2.2.2.1 rfl
        have hsplit : splitSep (w.map some ++ none :: w'.reverse.map some) = [w, w'.reverse] := by
          rw [splitSep_append_none, splitSep_map_some, splitSep_map_some]; rfl
        dsimp only
        refine ⟨fun j hj => ?_, ?_⟩
        · have hj0 : j = 0 := by rw [hsplit] at hj; simp at hj; omega
          subst hj0
          simp only [hsplit, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero,
            List.getElem_cons_succ, List.reverse_reverse]
          exact hst
        · simp only [hsplit, List.length_cons, List.length_nil, Nat.zero_add, Nat.add_sub_cancel,
            List.getElem_cons_succ, List.getElem_cons_zero, List.length_reverse]
          exact hlen
      · obtain ⟨s, rfl, hlen⟩ := (ih k₁ hlt 3 z₁ hy₁).1 rfl
        dsimp only
        refine ⟨fun j hj => ?_, by simpa [splitSep_map_some] using hlen⟩
        rw [splitSep_map_some] at hj; simp at hj

/-- Helper: sound characterization of `tagOddCFG T B w₀` nonterminals by strong induction on
derivation step count `k`. -/
private theorem tagOddCFG_sound (T : TagSystem 2) (B : ℕ) (w₀ : List ℕ) :
    ∀ (k : ℕ) (A : ℕ) (z : List (Option ℕ)),
      YieldsN (tagOddCFG T B w₀) k [Sym.nt A] z →
      (A = 3 → ∃ s : List ℕ, z = s.map some) ∧
      (∀ a, A = 4 + a → ∃ b : ℕ, ∃ u : List ℕ,
        z = u.reverse.map some ++ [some b, some a, none] ++ u.map some) ∧
      (A = 2 → ∃ w w' : List ℕ, tagStep T w = some w' ∧
        z = w.reverse.map some ++ none :: w'.map some) ∧
      (A = 1 →
        let segs := splitSep z
        ∀ j (hj : 2 * j + 1 < segs.length),
          tagStep T (segs[2 * j]'(by omega)).reverse = some (segs[2 * j + 1]'(by omega))) ∧
      (A = 0 →
        let segs := splitSep z
        segs[0]'(List.length_pos_of_ne_nil (splitSep_ne_nil z)) = w₀ ∧
        ∀ j (hj : 2 * j + 2 < segs.length),
          tagStep T (segs[2 * j + 1]'(by omega)).reverse = some (segs[2 * j + 2]'(by omega))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A z hy
    obtain ⟨r, k₁, k₂, z₁, z₂, hr, hAlhs, hk, rfl, hy₁, hy₂⟩ := yieldsN_cons_nt_iff.mp hy
    obtain ⟨rfl, rfl⟩ := yieldsN_nil_iff.mp hy₂
    have hlt : k₁ < k := by omega
    rw [List.append_nil]
    have hr_cases :
        r = ⟨0, w₀.map (fun c => Sym.tm (some c))⟩ ∨
        r = ⟨0, w₀.map (fun c => Sym.tm (some c)) ++ [Sym.tm none, Sym.nt 1]⟩ ∨
        r = ⟨1, [Sym.nt 2, Sym.tm none, Sym.nt 1]⟩ ∨
        r = ⟨1, [Sym.nt 2]⟩ ∨
        r = ⟨1, [Sym.nt 3]⟩ ∨
        r = ⟨3, []⟩ ∨
        (∃ c < B, r = ⟨3, [Sym.tm (some c), Sym.nt 3]⟩) ∨
        (∃ a < B, r = ⟨2, Sym.nt (4 + a) :: (tagRule T a).map (fun x => Sym.tm (some x))⟩) ∨
        (∃ a < B, ∃ c < B, r = ⟨4 + a, [Sym.tm (some c), Sym.nt (4 + a), Sym.tm (some c)]⟩) ∨
        (∃ a < B, ∃ b < B, r = ⟨4 + a, [Sym.tm (some b), Sym.tm (some a), Sym.tm none]⟩) := by
      simp only [tagOddCFG, tagOddBaseRules, List.mem_cons, List.mem_append, List.not_mem_nil,
        or_false, List.mem_map, List.mem_range, List.mem_flatMap, or_assoc] at hr
      rcases hr with rfl | rfl | h1 | h2 | h3 | h4 | ⟨c, hc, rfl⟩ | ⟨a, ha, rfl⟩ |
          ⟨a, ha, ⟨c, hc, rfl⟩ | ⟨b, hb, rfl⟩⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl h1))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h2)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h3))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, ha, rfl⟩)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨a, ha, c, hc, rfl⟩))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          ⟨a, ha, b, hb, rfl⟩))))))))
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hA; subst hA
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | ⟨c, _, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      all_goals try (dsimp at hAlhs; omega)
      · obtain ⟨rfl, rfl⟩ := yieldsN_nil_iff.mp hy₁
        exact ⟨[], rfl⟩
      · obtain ⟨z', rfl, hz'⟩ := yieldsN_cons_tm_iff.mp hy₁
        obtain ⟨s, rfl⟩ := (ih k₁ hlt 3 z' hz').1 rfl
        exact ⟨c :: s, rfl⟩
    · intro a hA; subst hA
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨a', _, c, _, rfl⟩ | ⟨a', _, b, _, rfl⟩
      all_goals try (dsimp at hAlhs; omega)
      · have haEq : a' = a := by dsimp at hAlhs; omega
        subst a'
        obtain ⟨z', rfl, hz'⟩ := yieldsN_cons_tm_iff.mp hy₁
        obtain ⟨j₁, j₂, u₁, u₂, hj, rfl, hu₁, hu₂⟩ :=
          (yieldsN_append_iff (α := [Sym.nt (4 + a)]) (β := [Sym.tm (some c)])).mp hz'
        obtain ⟨u₃, rfl, hu₃⟩ := yieldsN_cons_tm_iff.mp hu₂
        obtain ⟨rfl, rfl⟩ := yieldsN_nil_iff.mp hu₃
        obtain ⟨b, u, rfl⟩ := (ih j₁ (by omega) (4 + a) u₁ hu₁).2.1 a rfl
        refine ⟨b, u ++ [c], ?_⟩
        simp [List.reverse_append, List.append_assoc]
      · have haEq : a' = a := by dsimp at hAlhs; omega
        subst a'
        have hm := (yieldsN_map_tm_iff (tagOddCFG T B w₀)
          [some b, some a, none] k₁ z₁).mp (by simpa using hy₁)
        exact ⟨b, [], by simp [hm.2]⟩
    · intro hA; subst hA
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨a, _, rfl⟩ |
          ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      all_goals try (dsimp at hAlhs; omega)
      obtain ⟨j₁, j₂, u₁, u₂, hj, rfl, hu₁, hu₂⟩ :=
        (yieldsN_append_iff (α := [Sym.nt (4 + a)])
          (β := (tagRule T a).map (fun x => Sym.tm (some x)))).mp hy₁
      obtain ⟨b, u, rfl⟩ := (ih j₁ (by omega) (4 + a) u₁ hu₁).2.1 a rfl
      have hm := (yieldsN_map_tm_iff (tagOddCFG T B w₀)
        ((tagRule T a).map some) j₂ u₂).mp (by simpa [List.map_map, Function.comp_def] using hu₂)
      refine ⟨a :: b :: u, u ++ tagRule T a, tagStep2_cons_cons T a b u, ?_⟩
      simp [hm.2, List.append_assoc]
    · intro hA; subst hA
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      all_goals try (dsimp at hAlhs; omega)
      · obtain ⟨j₁, j₂, u₁, u₂, hj, rfl, hu₁, hu₂⟩ :=
          (yieldsN_append_iff (α := [Sym.nt 2]) (β := [Sym.tm none, Sym.nt 1])).mp hy₁
        obtain ⟨u₃, rfl, hu₃⟩ := yieldsN_cons_tm_iff.mp hu₂
        obtain ⟨w, w', hst, rfl⟩ := (ih j₁ (by omega) 2 u₁ hu₁).2.2.1 rfl
        have htail := (ih j₂ (by omega) 1 u₃ hu₃).2.2.2.1 rfl
        have hsplit : splitSep ((w.reverse.map some ++ none :: w'.map some) ++ none :: u₃) =
            w.reverse :: w' :: splitSep u₃ := by
          rw [splitSep_append_none, splitSep_append_none, splitSep_map_some, splitSep_map_some]; rfl
        dsimp only
        intro j hj'
        have hidx1 : (splitSep ((w.reverse.map some ++ none :: w'.map some) ++ none :: u₃))[2 * j]'(by omega) =
            (w.reverse :: w' :: splitSep u₃)[2 * j]'(by rw [← hsplit]; omega) := by simp only [hsplit]
        have hidx2 : (splitSep ((w.reverse.map some ++ none :: w'.map some) ++ none :: u₃))[2 * j + 1]'(by omega) =
            (w.reverse :: w' :: splitSep u₃)[2 * j + 1]'(by rw [← hsplit]; omega) := by simp only [hsplit]
        rw [hidx1, hidx2]
        cases j with
        | zero => simpa using hst
        | succ j' =>
          have hj'' : 2 * j' + 1 < (splitSep u₃).length := by rw [hsplit] at hj'; simp at hj'; omega
          simpa [Nat.mul_succ, Nat.add_assoc] using htail j' hj''
      · obtain ⟨w, w', hst, rfl⟩ := (ih k₁ hlt 2 z₁ hy₁).2.2.1 rfl
        have hsplit : splitSep (w.reverse.map some ++ none :: w'.map some) = [w.reverse, w'] := by
          rw [splitSep_append_none, splitSep_map_some, splitSep_map_some]; rfl
        dsimp only
        intro j hj'
        have hj0 : j = 0 := by rw [hsplit] at hj'; simp at hj'; omega
        subst hj0
        simp only [hsplit, Nat.mul_zero, Nat.zero_add, List.getElem_cons_zero,
          List.getElem_cons_succ, List.reverse_reverse]
        exact hst
      · obtain ⟨s, rfl⟩ := (ih k₁ hlt 3 z₁ hy₁).1 rfl
        dsimp only
        intro j hj'
        rw [splitSep_map_some] at hj'; simp at hj'
    · intro hA; subst hA
      rcases hr_cases with rfl | rfl | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
          ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
      all_goals try (dsimp at hAlhs; omega)
      · have hm := (yieldsN_map_tm_iff (tagOddCFG T B w₀) (w₀.map some) k₁ z₁).mp
          (by simpa [List.map_map, Function.comp_def] using hy₁)
        have hsp : splitSep z₁ = [w₀] := by rw [hm.2, splitSep_map_some]
        dsimp only
        refine ⟨by simp [hsp], fun j hj => by rw [hsp] at hj; simp at hj⟩
      · obtain ⟨j₁, j₂, u₁, u₂, hj, rfl, hu₁, hu₂⟩ :=
          (yieldsN_append_iff (α := w₀.map (fun c => Sym.tm (some c)))
            (β := [Sym.tm none, Sym.nt 1])).mp hy₁
        have hm := (yieldsN_map_tm_iff (tagOddCFG T B w₀) (w₀.map some) j₁ u₁).mp
          (by simpa [List.map_map, Function.comp_def] using hu₁)
        obtain ⟨u₃, rfl, hu₃⟩ := yieldsN_cons_tm_iff.mp hu₂
        have htail := (ih j₂ (by omega) 1 u₃ hu₃).2.2.2.1 rfl
        have hsplit : splitSep (u₁ ++ none :: u₃) = w₀ :: splitSep u₃ := by
          rw [hm.2, splitSep_append_none, splitSep_map_some]; rfl
        dsimp only
        refine ⟨by simp [hsplit], fun j hj' => ?_⟩
        have hj'' : 2 * j + 1 < (splitSep u₃).length := by rw [hsplit] at hj'; simp at hj'; omega
        have hidx1 : (splitSep (u₁ ++ none :: u₃))[2 * j + 1]'(by omega) =
            (splitSep u₃)[2 * j]'(by omega) := by simp [hsplit]
        have hidx2 : (splitSep (u₁ ++ none :: u₃))[2 * j + 2]'(by omega) =
            (splitSep u₃)[2 * j + 1]'(by omega) := by simp [hsplit]
        rw [hidx1, hidx2]
        exact htail j hj''

private theorem tagEvenCFG_derives_halted (T : TagSystem 2) (B : ℕ) (s : List ℕ)
    (hlen : s.length < 2) (hb : ∀ c ∈ s, c < B) :
    Yields (tagEvenCFG T B) [Sym.nt 3] (s.map some) := by
  cases s with
  | nil =>
    exact ⟨1, by simpa using YieldsN.cons_nt (r := ⟨3, []⟩) (by simp [tagEvenCFG]) .nil .nil⟩
  | cons c rest =>
    cases rest with
    | nil =>
      have hc : c < B := hb c (List.mem_cons_self ..)
      have hr : (⟨3, [Sym.tm (some c)]⟩ : Rule ℕ (Option ℕ)) ∈ (tagEvenCFG T B).rules := by
        simp only [tagEvenCFG, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inl (Or.inl (Or.inl (Or.inr ⟨c, hc, rfl⟩)))
      exact ⟨1, by simpa using YieldsN.cons_nt hr (.cons_tm (some c) .nil) .nil⟩
    | cons _ _ => simp at hlen

private theorem tagEvenCFG_derives_midFwd (T : TagSystem 2) (B a : ℕ) (ha : a < B) :
    ∀ u : List ℕ, (∀ c ∈ u, c < B) →
      Yields (tagEvenCFG T B) [Sym.nt (4 + a)]
        (u.map some ++ none :: (tagRule T a).reverse.map some ++ u.reverse.map some)
  | [], _ => by
    have hr : (⟨4 + a, Sym.tm none :: (tagRule T a).reverse.map (fun x => Sym.tm (some x))⟩ :
        Rule ℕ (Option ℕ)) ∈ (tagEvenCFG T B).rules := by
      simp only [tagEvenCFG, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
      exact Or.inl (Or.inr ⟨a, ha, Or.inl rfl⟩)
    have htm : YieldsN (tagEvenCFG T B) 0
        ((tagRule T a).reverse.map (fun x => Sym.tm (some x))) ((tagRule T a).reverse.map some) := by
      have := (yieldsN_map_tm_iff (tagEvenCFG T B) ((tagRule T a).reverse.map some) 0
        ((tagRule T a).reverse.map some)).mpr ⟨rfl, rfl⟩
      simpa [List.map_map, Function.comp_def] using this
    exact ⟨1, by simpa using YieldsN.cons_nt hr (.cons_tm none htm) .nil⟩
  | c :: u, hbu => by
    have hc : c < B := hbu c (List.mem_cons_self ..)
    obtain ⟨k, hk⟩ := tagEvenCFG_derives_midFwd T B a ha u
      (fun x hx => hbu x (List.mem_cons_of_mem _ hx))
    have hr : (⟨4 + a, [Sym.tm (some c), Sym.nt (4 + a), Sym.tm (some c)]⟩ :
        Rule ℕ (Option ℕ)) ∈ (tagEvenCFG T B).rules := by
      simp only [tagEvenCFG, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.mem_map]
      exact Or.inl (Or.inr ⟨a, ha, Or.inr ⟨c, hc, rfl⟩⟩)
    have hmid : YieldsN (tagEvenCFG T B) k
        [Sym.nt (4 + a), Sym.tm (some c)]
        ((u.map some ++ none :: (tagRule T a).reverse.map some ++ u.reverse.map some) ++ [some c]) :=
      (yieldsN_append_iff (α := [Sym.nt (4 + a)]) (β := [Sym.tm (some c)])).mpr
        ⟨k, 0, _, [some c], by omega, rfl, hk, .cons_tm _ .nil⟩
    exact ⟨k + 1, by simpa [List.append_assoc] using YieldsN.cons_nt hr (.cons_tm (some c) hmid) .nil⟩

private theorem tagEvenCFG_derives_fwd (T : TagSystem 2) (B : ℕ) {w w' : List ℕ}
    (hst : tagStep T w = some w') (hbw : ∀ c ∈ w, c < B) :
    Yields (tagEvenCFG T B) [Sym.nt 1] (w.map some ++ none :: w'.reverse.map some) := by
  cases w with
  | nil => simp [tagStep] at hst
  | cons a rest =>
    cases rest with
    | nil => simp [tagStep] at hst
    | cons b u =>
      rw [tagStep2_cons_cons, Option.some.injEq] at hst
      subst hst
      have ha : a < B := hbw a (List.mem_cons_self ..)
      have hb : b < B := hbw b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hbu : ∀ c ∈ u, c < B := fun c hc =>
        hbw c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
      obtain ⟨k, hk⟩ := tagEvenCFG_derives_midFwd T B a ha u hbu
      have hr : (⟨1, [Sym.tm (some a), Sym.tm (some b), Sym.nt (4 + a)]⟩ :
          Rule ℕ (Option ℕ)) ∈ (tagEvenCFG T B).rules := by
        simp only [tagEvenCFG, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_map]
        exact Or.inl (Or.inl (Or.inr ⟨a, ha, b, hb, rfl⟩))
      exact ⟨k + 1, by
        simpa [List.reverse_append, List.append_assoc] using
          YieldsN.cons_nt hr (.cons_tm (some a) (.cons_tm (some b) hk)) .nil⟩

private theorem tagEvenCFG_derives_fwdHalted (T : TagSystem 2) (B : ℕ) {w w' : List ℕ}
    (hst : tagStep T w = some w') (hlen : w'.length < 2) (hbw : ∀ c ∈ w, c < B) :
    Yields (tagEvenCFG T B) [Sym.nt 2] (w.map some ++ none :: w'.reverse.map some) := by
  match w with
  | [] | [_] => simp [tagStep] at hst
  | a :: b :: u =>
    rw [tagStep2_cons_cons, Option.some.injEq] at hst; subst hst
    have ha : a < B := hbw a (List.mem_cons_self ..)
    have hb : b < B := hbw b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    match u with
    | [] =>
      have htr : (tagRule T a).length < 2 := by simpa using hlen
      have hr : (⟨2, [Sym.tm (some a), Sym.tm (some b), Sym.tm none] ++
          (tagRule T a).reverse.map (fun x => Sym.tm (some x))⟩ : Rule ℕ (Option ℕ)) ∈
          (tagEvenCFG T B).rules := by
        simp only [tagEvenCFG, List.mem_append, List.mem_flatMap, List.mem_range]
        right; refine ⟨a, ha, ?_⟩; simp only [htr, ↓reduceIte]
        exact List.mem_append_left _ (List.mem_map.mpr ⟨b, List.mem_range.mpr hb, rfl⟩)
      have htm : YieldsN (tagEvenCFG T B) 0
          ([Sym.tm (some a), Sym.tm (some b), Sym.tm none] ++
            (tagRule T a).reverse.map (fun x => Sym.tm (some x)))
          ([some a, some b, none] ++ (tagRule T a).reverse.map some) := by
        simpa [List.map_map, Function.comp_def] using
          (yieldsN_map_tm_iff (tagEvenCFG T B)
            ([some a, some b, none] ++ (tagRule T a).reverse.map some) 0 _).mpr ⟨rfl, rfl⟩
      exact ⟨1, by simpa using YieldsN.cons_nt hr htm .nil⟩
    | [c] =>
      have hnil : tagRule T a = [] := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen
        exact List.eq_nil_of_length_eq_zero (by omega)
      have hc : c < B := hbw c (by simp)
      have hr : (⟨2, [Sym.tm (some a), Sym.tm (some b), Sym.tm (some c), Sym.tm none,
          Sym.tm (some c)]⟩ : Rule ℕ (Option ℕ)) ∈ (tagEvenCFG T B).rules := by
        simp only [tagEvenCFG, List.mem_append, List.mem_flatMap, List.mem_range]
        right; refine ⟨a, ha, ?_⟩; simp only [hnil, List.length_nil, Nat.zero_lt_two,
          List.isEmpty_nil, ↓reduceIte]
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, List.mem_range.mpr hb,
          List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩⟩)
      exact ⟨1, by
        simpa [hnil] using YieldsN.cons_nt hr
          (.cons_tm _ (.cons_tm _ (.cons_tm _ (.cons_tm _ (.cons_tm _ .nil))))) .nil⟩
    | _ :: _ :: _ => simp only [List.length_append, List.length_cons] at hlen; omega

private theorem tagOddCFG_derives_anyWord (T : TagSystem 2) (B : ℕ) (w₀ : List ℕ) :
    ∀ s : List ℕ, (∀ c ∈ s, c < B) → Yields (tagOddCFG T B w₀) [Sym.nt 3] (s.map some)
  | [], _ => by
    have hr : (⟨3, []⟩ : Rule ℕ (Option ℕ)) ∈ (tagOddCFG T B w₀).rules := by
      simp [tagOddCFG, tagOddBaseRules]
    exact ⟨1, by simpa using YieldsN.cons_nt hr .nil .nil⟩
  | c :: s, hbs => by
    have hc : c < B := hbs c (List.mem_cons_self ..)
    obtain ⟨k, hk⟩ := tagOddCFG_derives_anyWord T B w₀ s
      (fun x hx => hbs x (List.mem_cons_of_mem _ hx))
    have hr : (⟨3, [Sym.tm (some c), Sym.nt 3]⟩ : Rule ℕ (Option ℕ)) ∈
        (tagOddCFG T B w₀).rules := by
      simp only [tagOddCFG, tagOddBaseRules, List.mem_cons, List.mem_append, List.mem_map,
        List.mem_range]
      exact Or.inr (Or.inr (Or.inl (Or.inl (Or.inr ⟨c, hc, rfl⟩))))
    exact ⟨k + 1, by simpa using YieldsN.cons_nt hr (.cons_tm (some c) hk) .nil⟩

private theorem tagOddCFG_derives_midRev (T : TagSystem 2) (B : ℕ) (w₀ : List ℕ)
    (a b : ℕ) (ha : a < B) (hb : b < B) :
    ∀ u : List ℕ, (∀ c ∈ u, c < B) →
      Yields (tagOddCFG T B w₀) [Sym.nt (4 + a)]
        (u.reverse.map some ++ [some b, some a, none] ++ u.map some) := by
  intro u
  induction u using List.reverseRecOn with
  | nil =>
    intro _
    have hr : (⟨4 + a, [Sym.tm (some b), Sym.tm (some a), Sym.tm none]⟩ :
        Rule ℕ (Option ℕ)) ∈ (tagOddCFG T B w₀).rules := by
      simp only [tagOddCFG, tagOddBaseRules, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_range, List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨a, ha, Or.inr ⟨b, hb, rfl⟩⟩))
    exact ⟨1, by simpa using YieldsN.cons_nt hr (.cons_tm _ (.cons_tm _ (.cons_tm _ .nil))) .nil⟩
  | append_singleton u c ih =>
    intro hbu
    have hc : c < B := hbu c (by simp)
    obtain ⟨k, hk⟩ := ih (fun x hx => hbu x (List.mem_append_left _ hx))
    have hr : (⟨4 + a, [Sym.tm (some c), Sym.nt (4 + a), Sym.tm (some c)]⟩ :
        Rule ℕ (Option ℕ)) ∈ (tagOddCFG T B w₀).rules := by
      simp only [tagOddCFG, tagOddBaseRules, List.mem_cons, List.mem_append, List.mem_flatMap,
        List.mem_range, List.mem_map]
      exact Or.inr (Or.inr (Or.inr ⟨a, ha, Or.inl ⟨c, hc, rfl⟩⟩))
    have hmid : YieldsN (tagOddCFG T B w₀) k [Sym.nt (4 + a), Sym.tm (some c)]
        ((u.reverse.map some ++ [some b, some a, none] ++ u.map some) ++ [some c]) :=
      (yieldsN_append_iff (α := [Sym.nt (4 + a)]) (β := [Sym.tm (some c)])).mpr
        ⟨k, 0, _, [some c], by omega, rfl, hk, .cons_tm _ .nil⟩
    exact ⟨k + 1, by
      simpa [List.reverse_append, List.append_assoc] using
        YieldsN.cons_nt hr (.cons_tm (some c) hmid) .nil⟩

private theorem tagOddCFG_derives_rev (T : TagSystem 2) (B : ℕ) (w₀ : List ℕ) {w w' : List ℕ}
    (hst : tagStep T w = some w') (hbw : ∀ c ∈ w, c < B) :
    Yields (tagOddCFG T B w₀) [Sym.nt 2] (w.reverse.map some ++ none :: w'.map some) := by
  cases w with
  | nil => simp [tagStep] at hst
  | cons a rest =>
    cases rest with
    | nil => simp [tagStep] at hst
    | cons b u =>
      rw [tagStep2_cons_cons, Option.some.injEq] at hst
      subst hst
      have ha : a < B := hbw a (List.mem_cons_self ..)
      have hb : b < B := hbw b (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have hbu : ∀ c ∈ u, c < B := fun c hc =>
        hbw c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))
      obtain ⟨k, hk⟩ := tagOddCFG_derives_midRev T B w₀ a b ha hb u hbu
      have hr : (⟨2, Sym.nt (4 + a) :: (tagRule T a).map (fun x => Sym.tm (some x))⟩ :
          Rule ℕ (Option ℕ)) ∈ (tagOddCFG T B w₀).rules := by
        simp only [tagOddCFG, tagOddBaseRules, List.mem_cons, List.mem_append, List.mem_map,
          List.mem_range]
        exact Or.inr (Or.inr (Or.inl (Or.inr ⟨a, ha, rfl⟩)))
      have htm : YieldsN (tagOddCFG T B w₀) 0
          ((tagRule T a).map (fun x => Sym.tm (some x))) ((tagRule T a).map some) := by
        have := (yieldsN_map_tm_iff (tagOddCFG T B w₀) ((tagRule T a).map some) 0 _).mpr ⟨rfl, rfl⟩
        simpa [List.map_map, Function.comp_def] using this
      have happ : YieldsN (tagOddCFG T B w₀) k
          (Sym.nt (4 + a) :: (tagRule T a).map (fun x => Sym.tm (some x)))
          ((u.reverse.map some ++ [some b, some a, none] ++ u.map some) ++ (tagRule T a).map some) :=
        (yieldsN_append_iff (α := [Sym.nt (4 + a)])
          (β := (tagRule T a).map (fun x => Sym.tm (some x)))).mpr
          ⟨k, 0, _, _, by omega, rfl, hk, htm⟩
      exact ⟨k + 1, by simpa [List.append_assoc] using YieldsN.cons_nt hr happ .nil⟩

private theorem tagEvenCFG_complete (T : TagSystem 2) (B : ℕ) :
    ∀ (n : ℕ) (w w_end : List ℕ),
      TagHaltsIn T n w w_end →
      (∀ c ∈ w, c < B) →
      (∀ a c, c ∈ tagRule T a → c < B) →
      ∃ segs : List (List ℕ),
        ∃ hlen : segs.length = n + 1,
        (∀ i (hi : i ≤ n),
          tagStepN T i w = some (if i % 2 = 0 then segs[i]'(by omega)
            else (segs[i]'(by omega)).reverse)) ∧
        joinSep segs ∈ lang (tagEvenCFG T B) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w w_end ⟨hrun, hnone⟩ hbw hB
    have hstep_bound : ∀ u v, tagStep T u = some v → (∀ c ∈ u, c < B) → (∀ c ∈ v, c < B) := by
      intro u v hst hbu c hc
      match u with
      | [] | [_] => simp [tagStep] at hst
      | a :: b :: u' =>
        rw [tagStep2_cons_cons, Option.some.injEq] at hst; subst hst
        rcases List.mem_append.mp hc with h1 | h2
        · exact hbu c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))
        · exact hB a c h2
    have hlt2_of_none : ∀ u : List ℕ, tagStep T u = none → u.length < 2 := by
      intro u h; unfold tagStep at h; split_ifs at h with hl
      · exact hl
      · cases u with | nil => simp at hl | cons _ _ => simp at h
    cases n with
    | zero =>
      simp only [detStepN_zero, Option.some.injEq] at hrun; subst hrun
      obtain ⟨k, hk⟩ := tagEvenCFG_derives_halted T B w (hlt2_of_none w hnone) hbw
      refine ⟨[w], rfl, fun i hi => by have hi0 : i = 0 := by { omega }; subst hi0; rfl, ?_⟩
      rw [mem_lang_iff_yields]
      have hr0 : (⟨0, [Sym.nt 3]⟩ : Rule ℕ (Option ℕ)) ∈ (tagEvenCFG T B).rules := by simp [tagEvenCFG]
      exact ⟨k + 1, by simpa [joinSep, tagEvenCFG] using YieldsN.cons_nt hr0 hk .nil⟩
    | succ n' =>
      change detStepN (tagStep T) (n' + 1) w = some w_end at hrun; rw [detStepN_succ] at hrun
      cases hst1 : tagStep T w with
      | none => rw [hst1] at hrun; cases hrun
      | some w₁ =>
        rw [hst1, Option.bind_some] at hrun; have hbw₁ := hstep_bound w w₁ hst1 hbw
        cases n' with
        | zero =>
          simp only [detStepN_zero, Option.some.injEq] at hrun; subst hrun
          obtain ⟨k, hk⟩ := tagEvenCFG_derives_fwdHalted T B hst1 (hlt2_of_none w₁ hnone) hbw
          refine ⟨[w, w₁.reverse], rfl, fun i hi => ?_, ?_⟩
          · cases i with
            | zero => rfl
            | succ i' => have hi0 : i' = 0 := by { omega }; subst hi0; simpa [detStepN_one] using hst1
          · rw [mem_lang_iff_yields]
            have hr0 : (⟨0, [Sym.nt 2]⟩ : Rule ℕ (Option ℕ)) ∈ (tagEvenCFG T B).rules := by simp [tagEvenCFG]
            exact ⟨k + 1, by simpa [joinSep, tagEvenCFG] using YieldsN.cons_nt hr0 hk .nil⟩
        | succ m =>
          rw [detStepN_succ] at hrun
          cases hst2 : tagStep T w₁ with
          | none => rw [hst2] at hrun; cases hrun
          | some w₂ =>
            rw [hst2, Option.bind_some] at hrun; have hbw₂ := hstep_bound w₁ w₂ hst2 hbw₁
            obtain ⟨segs', hlen', hstep', hmem'⟩ := ih m (by omega) w₂ w_end ⟨hrun, hnone⟩ hbw₂ hB
            obtain ⟨k₁, hk₁⟩ := tagEvenCFG_derives_fwd T B hst1 hbw
            obtain ⟨k₂, hk₂⟩ := mem_lang_iff_yields.mp hmem'
            have hsegs'_ne : segs' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
            have hjoin : joinSep (w :: w₁.reverse :: segs') =
                (w.map some ++ none :: w₁.reverse.map some) ++ none :: joinSep segs' := by
              cases segs' with
              | nil => exact absurd rfl hsegs'_ne
              | cons _ _ => simp [joinSep, List.append_assoc]
            refine ⟨w :: w₁.reverse :: segs', by simp [hlen'], fun i hi => ?_, ?_⟩
            · match i with
              | 0 => rfl
              | 1 => simpa [detStepN_one] using hst1
              | i'' + 2 =>
                have hpar : (i'' + 2) % 2 = i'' % 2 := by omega
                have hstep2 : tagStepN T (i'' + 2) w = tagStepN T i'' w₂ := by
                  change detStepN (tagStep T) (i'' + 2) w = detStepN (tagStep T) i'' w₂
                  rw [show i'' + 2 = 2 + i'' by omega, detStepN_add,
                    show detStepN (tagStep T) 2 w = some w₂ by simp [detStepN, hst1, hst2],
                    Option.bind_some]
                simpa [hpar, hstep2] using hstep' i'' (by omega)
            · rw [mem_lang_iff_yields, hjoin]
              have hrhs : YieldsN (tagEvenCFG T B) (k₁ + k₂) [Sym.nt 1, Sym.tm none, Sym.nt 0]
                  ((w.map some ++ none :: w₁.reverse.map some) ++ none :: joinSep segs') :=
                (yieldsN_append_iff (α := [Sym.nt 1]) (β := [Sym.tm none, Sym.nt 0])).mpr
                  ⟨k₁, k₂, _, _, rfl, rfl, hk₁, .cons_tm none hk₂⟩
              have hr0 : (⟨0, [Sym.nt 1, Sym.tm none, Sym.nt 0]⟩ : Rule ℕ (Option ℕ)) ∈
                  (tagEvenCFG T B).rules := by simp [tagEvenCFG]
              exact ⟨k₁ + k₂ + 1, by simpa [tagEvenCFG] using YieldsN.cons_nt hr0 hrhs .nil⟩

private theorem tagOddCFG_complete_tail (T : TagSystem 2) (B : ℕ) (w₀ : List ℕ) :
    ∀ (segs : List (List ℕ)),
      segs ≠ [] →
      (∀ s ∈ segs, ∀ c ∈ s, c < B) →
      (∀ j (hj : 2 * j + 1 < segs.length),
        tagStep T (segs[2 * j]'(by omega)).reverse = some (segs[2 * j + 1]'(by omega))) →
      Yields (tagOddCFG T B w₀) [Sym.nt 1] (joinSep segs) := by
  suffices hmain : ∀ (len : ℕ) (segs : List (List ℕ)), segs.length = len →
      segs ≠ [] →
      (∀ s ∈ segs, ∀ c ∈ s, c < B) →
      (∀ j (hj : 2 * j + 1 < segs.length),
        tagStep T (segs[2 * j]'(by omega)).reverse = some (segs[2 * j + 1]'(by omega))) →
      Yields (tagOddCFG T B w₀) [Sym.nt 1] (joinSep segs) by
    intro segs; exact hmain segs.length segs rfl
  intro len
  induction len using Nat.strong_induction_on with
  | h len ih =>
    intro segs hlen hne hbound hstep
    cases segs with
    | nil => exact absurd rfl hne
    | cons s₁ rest =>
      cases rest with
      | nil =>
        obtain ⟨k, hk⟩ := tagOddCFG_derives_anyWord T B w₀ s₁ (hbound s₁ (List.mem_cons_self ..))
        have hr1 : (⟨1, [Sym.nt 3]⟩ : Rule ℕ (Option ℕ)) ∈ (tagOddCFG T B w₀).rules := by
          simp [tagOddCFG, tagOddBaseRules]
        exact ⟨k + 1, by simpa [joinSep] using YieldsN.cons_nt hr1 hk .nil⟩
      | cons s₂ rest' =>
        have hst : tagStep T s₁.reverse = some s₂ := by
          simpa using hstep 0 (by simp)
        have hb₁ : ∀ c ∈ s₁.reverse, c < B := fun c hc =>
          hbound s₁ (List.mem_cons_self ..) c (List.mem_reverse.mp hc)
        obtain ⟨k₁, hk₁⟩ := tagOddCFG_derives_rev T B w₀ hst hb₁
        cases rest' with
        | nil =>
          have hr1 : (⟨1, [Sym.nt 2]⟩ : Rule ℕ (Option ℕ)) ∈ (tagOddCFG T B w₀).rules := by
            simp [tagOddCFG, tagOddBaseRules]
          exact ⟨k₁ + 1, by simpa [joinSep] using YieldsN.cons_nt hr1 hk₁ .nil⟩
        | cons s₃ rest'' =>
          have hsub_len : (s₃ :: rest'').length < len := by subst hlen; simp
          obtain ⟨k₂, hk₂⟩ := ih (s₃ :: rest'').length hsub_len (s₃ :: rest'') rfl
            (List.cons_ne_nil _ _)
            (fun s hs => hbound s (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)))
            (fun j hj => by
              have hj' : 2 * (j + 1) + 1 < (s₁ :: s₂ :: s₃ :: rest'').length := by simp at hj ⊢; omega
              simpa [Nat.mul_succ, Nat.add_assoc] using hstep (j + 1) hj')
          have hjoin : joinSep (s₁ :: s₂ :: s₃ :: rest'') =
              (s₁.reverse.reverse.map some ++ none :: s₂.map some) ++
                none :: joinSep (s₃ :: rest'') := by
            simp [joinSep, List.append_assoc]
          rw [hjoin]
          have hrhs : YieldsN (tagOddCFG T B w₀) (k₁ + k₂)
              [Sym.nt 2, Sym.tm none, Sym.nt 1]
              ((s₁.reverse.reverse.map some ++ none :: s₂.map some) ++
                none :: joinSep (s₃ :: rest'')) :=
            (yieldsN_append_iff (α := [Sym.nt 2]) (β := [Sym.tm none, Sym.nt 1])).mpr
              ⟨k₁, k₂, _, _, rfl, rfl, hk₁, .cons_tm none hk₂⟩
          have hr1 : (⟨1, [Sym.nt 2, Sym.tm none, Sym.nt 1]⟩ : Rule ℕ (Option ℕ)) ∈
              (tagOddCFG T B w₀).rules := by simp [tagOddCFG, tagOddBaseRules]
          exact ⟨k₁ + k₂ + 1, by simpa using YieldsN.cons_nt hr1 hrhs .nil⟩

/-- **Exact Post `2`-Tag Halting ↔ CFG Intersection Nonemptiness Reduction:**
For any `2`-Tag system `T`, bound `B` exceeding all symbols of `w₀` and `T.prod`,
`TagHaltsFrom T w₀ ↔ (lang (tagEvenCFG T B) ∩ lang (tagOddCFG T B w₀)).Nonempty`. -/
theorem tagHaltsFrom_iff_cfg_inter_nonempty (T : TagSystem 2) (B : ℕ) (w₀ : List ℕ)
    (hbw₀ : ∀ c ∈ w₀, c < B) (hB : ∀ a c, c ∈ tagRule T a → c < B) :
    TagHaltsFrom T w₀ ↔ (lang (tagEvenCFG T B) ∩ lang (tagOddCFG T B w₀)).Nonempty := by
  constructor
  · rintro ⟨n, w_end, hHalt⟩
    obtain ⟨segs, hlen, hstep, hmem_even⟩ := tagEvenCFG_complete T B n w₀ w_end hHalt hbw₀ hB
    have hstep_bound : ∀ i u, tagStepN T i w₀ = some u → ∀ c ∈ u, c < B := by
      intro i
      induction i with
      | zero =>
        intro u hu; simp only [detStepN_zero, Option.some.injEq] at hu
        subst hu; exact hbw₀
      | succ i ih =>
        intro u hu
        change detStepN (tagStep T) (i + 1) w₀ = some u at hu
        rw [detStepN_add] at hu
        cases hprev : detStepN (tagStep T) i w₀ with
        | none => rw [hprev] at hu; cases hu
        | some v =>
          rw [hprev, Option.bind_some, detStepN_one] at hu
          have hbv := ih v hprev
          intro c hc
          cases v with
          | nil => simp [tagStep] at hu
          | cons a rest =>
            cases rest with
            | nil => simp [tagStep] at hu
            | cons b v' =>
              rw [tagStep2_cons_cons, Option.some.injEq] at hu
              subst hu
              rcases List.mem_append.mp hc with h1 | h2
              · exact hbv c (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1))
              · exact hB a c h2
    have hseg_bound : ∀ i (hi : i < segs.length), ∀ c ∈ segs[i], c < B := by
      intro i hi c hc
      have hst := hstep i (by omega)
      split_ifs at hst
      · exact hstep_bound i _ hst c hc
      · exact hstep_bound i _ hst c (List.mem_reverse.mpr hc)
    have hsegs0 : segs[0]'(by omega) = w₀ := by
      have h0 := hstep 0 (Nat.zero_le n)
      simp only [detStepN_zero, Nat.zero_mod, ↓reduceIte, Option.some.injEq] at h0
      exact h0.symm
    have hmem_odd : joinSep segs ∈ lang (tagOddCFG T B w₀) := by
      cases hsegs : segs with
      | nil => rw [hsegs] at hlen; simp at hlen
      | cons s₀ rest =>
        have hs0 : s₀ = w₀ := by simpa [hsegs] using hsegs0
        rw [hs0, mem_lang_iff_yields]
        have htm : YieldsN (tagOddCFG T B w₀) 0 (w₀.map (fun c => Sym.tm (some c))) (w₀.map some) := by
          have := (yieldsN_map_tm_iff (tagOddCFG T B w₀) (w₀.map some) 0 _).mpr ⟨rfl, rfl⟩
          simpa [List.map_map, Function.comp_def] using this
        cases rest with
        | nil =>
          have hr0 : (⟨0, w₀.map (fun c => Sym.tm (some c))⟩ : Rule ℕ (Option ℕ)) ∈
              (tagOddCFG T B w₀).rules := List.mem_cons_self ..
          exact ⟨1, by simpa [joinSep, tagOddCFG] using YieldsN.cons_nt hr0 htm .nil⟩
        | cons s₁ rest' =>
          have hbound_rest : ∀ s ∈ s₁ :: rest', ∀ c ∈ s, c < B := by
            intro s hs
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
            have hi' : i + 1 < segs.length := by simp [hsegs] at hi ⊢; omega
            simpa [hsegs] using hseg_bound (i + 1) hi'
          have hodd_step : ∀ j (hj : 2 * j + 1 < (s₁ :: rest').length),
              tagStep T ((s₁ :: rest')[2 * j]'(by omega)).reverse =
                some ((s₁ :: rest')[2 * j + 1]'(by omega)) := by
            intro j hj
            have hlen' : (s₀ :: s₁ :: rest').length = n + 1 := by simpa [hsegs] using hlen
            have hj1 : 2 * j + 1 ≤ n := by simp at hj hlen'; omega
            have hj2 : 2 * j + 2 ≤ n := by simp at hj hlen'; omega
            have h1 := hstep (2 * j + 1) hj1
            have h2 := hstep (2 * j + 2) hj2
            have hp1 : (2 * j + 1) % 2 ≠ 0 := by omega
            have hp2 : (2 * j + 2) % 2 = 0 := by omega
            simp only [hp1, ↓reduceIte] at h1
            simp only [hp2, ↓reduceIte] at h2
            change detStepN (tagStep T) (2 * j + 1 + 1) w₀ = _ at h2
            rw [detStepN_add, show detStepN (tagStep T) (2 * j + 1) w₀ =
              some (segs[2 * j + 1]'(by omega)).reverse from h1,
              Option.bind_some, detStepN_one] at h2
            simpa [hsegs] using h2
          obtain ⟨kt, hkt⟩ := tagOddCFG_complete_tail T B w₀ (s₁ :: rest')
            (List.cons_ne_nil _ _) hbound_rest hodd_step
          have hrhs : YieldsN (tagOddCFG T B w₀) kt
              (w₀.map (fun c => Sym.tm (some c)) ++ [Sym.tm none, Sym.nt 1])
              (w₀.map some ++ none :: joinSep (s₁ :: rest')) :=
            (yieldsN_append_iff (α := w₀.map (fun c => Sym.tm (some c)))
              (β := [Sym.tm none, Sym.nt 1])).mpr
              ⟨0, kt, _, _, by omega, rfl, htm, .cons_tm none hkt⟩
          have hr0 : (⟨0, w₀.map (fun c => Sym.tm (some c)) ++ [Sym.tm none, Sym.nt 1]⟩ :
              Rule ℕ (Option ℕ)) ∈ (tagOddCFG T B w₀).rules :=
            List.mem_cons_of_mem _ (List.mem_cons_self ..)
          exact ⟨kt + 1, by simpa [joinSep, tagOddCFG] using YieldsN.cons_nt hr0 hrhs .nil⟩
    exact ⟨joinSep segs, hmem_even, hmem_odd⟩
  · rintro ⟨z, heven, hodd⟩
    obtain ⟨ke, hke⟩ := mem_lang_iff_yields.mp heven
    obtain ⟨ko, hko⟩ := mem_lang_iff_yields.mp hodd
    have he := (tagEvenCFG_sound T B ke 0 z hke).2.2.2.2 rfl
    have ho := (tagOddCFG_sound T B w₀ ko 0 z hko).2.2.2.2 rfl
    set segs := splitSep z
    have hpos : 0 < segs.length := List.length_pos_of_ne_nil (splitSep_ne_nil z)
    let wordAt : (i : ℕ) → i < segs.length → List ℕ :=
      fun i hi => if i % 2 = 0 then segs[i] else segs[i].reverse
    have hstep_all : ∀ i (hi : i + 1 < segs.length),
        tagStep T (wordAt i (by omega)) = some (wordAt (i + 1) hi) := by
      intro i hi
      by_cases hp : i % 2 = 0
      · have hj : 2 * (i / 2) = i := by omega
        have hj1 : 2 * (i / 2) + 1 = i + 1 := by omega
        have hp1 : (i + 1) % 2 ≠ 0 := by omega
        simp only [wordAt, hp, hp1, ↓reduceIte]
        have h := he.1 (i / 2) (by change 2 * (i / 2) + 1 < segs.length; omega)
        simpa [segs, hj, hj1] using h
      · have hj : 2 * (i / 2) + 1 = i := by omega
        have hj1 : 2 * (i / 2) + 2 = i + 1 := by omega
        have hp1 : (i + 1) % 2 = 0 := by omega
        simp only [wordAt, hp, hp1, ↓reduceIte]
        have h := ho.2 (i / 2) (by change 2 * (i / 2) + 2 < segs.length; omega)
        simpa [segs, hj, hj1] using h
    have hrun_all : ∀ i (hi : i < segs.length),
        tagStepN T i w₀ = some (wordAt i hi) := by
      intro i
      induction i with
      | zero =>
        intro hi
        simp only [tagStepN, detStepN_zero, wordAt, Nat.zero_mod, ↓reduceIte, Option.some.injEq]
        exact ho.1.symm
      | succ i ih =>
        intro hi
        change detStepN (tagStep T) (i + 1) w₀ = some (wordAt (i + 1) hi)
        rw [detStepN_add, show detStepN (tagStep T) i w₀ = some (wordAt i (by omega)) from
          ih (by omega), Option.bind_some, detStepN_one]
        exact hstep_all i hi
    have hlast_lt : segs.length - 1 < segs.length := Nat.sub_lt hpos Nat.zero_lt_one
    refine ⟨segs.length - 1, wordAt (segs.length - 1) hlast_lt,
      hrun_all (segs.length - 1) hlast_lt, ?_⟩
    have hlen_last : (wordAt (segs.length - 1) hlast_lt).length < 2 := by
      dsimp only [wordAt]
      split_ifs
      · exact he.2
      · simpa using he.2
    unfold tagStep
    simp only [hlen_last, ↓reduceIte]

/-! ### 5B. Computable Encoding of `2`-Variable CFHGs and Undecidability Theorems -/

/-- Concrete `Encodable` representation of a finite `2`-variable CFHG over alphabet `Option ℕ`. -/
abbrev EncCFHG2 := (Bool × Bool) × ℕ × List (ℕ × List (ℕ ⊕ (Option (Option ℕ) × Option (Option ℕ))))

/-- Decodes an `EncCFHG2` symbol into a `GreibCFG` symbol over `Fin 2 → Option (Option ℕ)`. -/
def decodeEnc2Sym : ℕ ⊕ (Option (Option ℕ) × Option (Option ℕ)) →
    Sym ℕ (Fin 2 → Option (Option ℕ))
  | Sum.inl A => Sym.nt A
  | Sum.inr p => Sym.tm (mkPair2 p.1 p.2)

/-- Decodes an `EncCFHG2` into a Frenkel–Sheinvald `CFHG (Option ℕ)`. -/
def decodeEncCFHG2 (e : EncCFHG2) : CFHG (Option ℕ) where
  k := 2
  quants := fun i => if i.val = 0 then e.1.1 else e.1.2
  hat := greibToMathlib
    { start := e.2.1
      rules := e.2.2.map fun r => ⟨r.1, r.2.map decodeEnc2Sym⟩ }

/-- Encodes `pairConcatCFG G₁ G₂` (with `G₁, G₂ : GreibCFG ℕ (Option ℕ)`) into `EncCFHG2` using
`0` for the fresh start symbol, `2 * A + 1` for left nonterminals, and `2 * B + 2` for right
nonterminals. -/
def encodePairRuleLeft (r : Rule ℕ (Option ℕ)) :
    ℕ × List (ℕ ⊕ (Option (Option ℕ) × Option (Option ℕ))) :=
  (2 * r.lhs + 1, r.rhs.map fun s =>
    match s with
    | Sym.nt A => Sum.inl (2 * A + 1)
    | Sym.tm a => Sum.inr (some a, none))

/-- Right-track rule encoding into `EncCFHG2`. -/
def encodePairRuleRight (r : Rule ℕ (Option ℕ)) :
    ℕ × List (ℕ ⊕ (Option (Option ℕ) × Option (Option ℕ))) :=
  (2 * r.lhs + 2, r.rhs.map fun s =>
    match s with
    | Sym.nt B => Sum.inl (2 * B + 2)
    | Sym.tm b => Sum.inr (none, some b))

/-- Builds an `EncCFHG2` with quantifier pair `(q₀, q₁)` from `G₁, G₂ : GreibCFG ℕ (Option ℕ)`. -/
def mkEncPairCFHG2 (q₀ q₁ : Bool) (G₁ G₂ : GreibCFG ℕ (Option ℕ)) : EncCFHG2 :=
  ((q₀, q₁), 0,
    (0, [Sum.inl (2 * G₁.start + 1), Sum.inl (2 * G₂.start + 2)]) ::
    (G₁.rules.map encodePairRuleLeft ++ G₂.rules.map encodePairRuleRight))

private def encNTMap : Option (ℕ ⊕ ℕ) → ℕ
  | none => 0
  | some (Sum.inl A) => 2 * A + 1
  | some (Sum.inr B) => 2 * B + 2

private theorem encNTMap_injective : Function.Injective encNTMap := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y' => cases y' <;> simp [encNTMap] at h
  | some x' =>
    cases y with
    | none => cases x' <;> simp [encNTMap] at h
    | some y' =>
      cases x' with
      | inl a =>
        cases y' with
        | inl b => simp only [encNTMap] at h; congr 2; omega
        | inr b => simp only [encNTMap] at h; omega
      | inr a =>
        cases y' with
        | inl b => simp only [encNTMap] at h; omega
        | inr b => simp only [encNTMap] at h; congr 2; omega

/-- Language preservation under injective nonterminal renaming of a `GreibCFG`. -/
private theorem greibCFG_lang_mapNT {N₁ N₂ T : Type} (f : N₁ → N₂) (hf : Function.Injective f)
    (G : GreibCFG N₁ T) :
    lang (⟨f G.start, G.rules.map (mapRule f id)⟩ : GreibCFG N₂ T) = lang G := by
  let G' : GreibCFG N₂ T := ⟨f G.start, G.rules.map (mapRule f id)⟩
  have hfwd : ∀ {k : ℕ} {γ : List (Sym N₁ T)} {w : List T},
      YieldsN G k γ w → YieldsN G' k (γ.map (mapSym f id)) w := fun hy => by
    induction hy with
    | nil => exact .nil
    | cons_tm a _ ih => exact .cons_tm a ih
    | cons_nt hr _ _ ih₁ ih₂ => exact .cons_nt (List.mem_map.mpr ⟨_, hr, rfl⟩) ih₁ ih₂
  have hrev : ∀ {k : ℕ} {δ : List (Sym N₂ T)} {w : List T},
      YieldsN G' k δ w → ∀ γ : List (Sym N₁ T), δ = γ.map (mapSym f id) → YieldsN G k γ w := by
    intro k δ w hy
    induction hy with
    | nil => intro γ hγ; cases γ with | nil => exact .nil | cons _ _ => simp at hγ
    | cons_tm a _ ih =>
      intro γ hγ
      match γ with
      | [] | Sym.nt _ :: _ => simp [mapSym] at hγ
      | Sym.tm a' :: γ' =>
        simp only [List.map_cons, mapSym, id_eq, List.cons.injEq, Sym.tm.injEq] at hγ
        obtain ⟨rfl, rfl⟩ := hγ; exact .cons_tm a (ih γ' rfl)
    | cons_nt hr _ _ ih₁ ih₂ =>
      intro γ hγ
      match γ with
      | [] | Sym.tm _ :: _ => simp [mapSym] at hγ
      | Sym.nt A :: γ' =>
        simp only [List.map_cons, mapSym, List.cons.injEq, Sym.nt.injEq] at hγ
        obtain ⟨hlhs, hγ'⟩ := hγ; obtain ⟨r, hrG, hrEq⟩ := List.mem_map.mp hr
        have hA : r.lhs = A := hf (by simpa [← hrEq, mapRule] using hlhs)
        subst hA; exact .cons_nt hrG (ih₁ r.rhs (by rw [← hrEq]; rfl)) (ih₂ γ' hγ')
  ext w; rw [mem_lang_iff_yields, mem_lang_iff_yields]
  exact ⟨fun ⟨k, hk⟩ => ⟨k, hrev hk [Sym.nt G.start] rfl⟩, fun ⟨k, hk⟩ => ⟨k, hfwd hk⟩⟩

/-- Exact equivalence between `decodeEncCFHG2 (mkEncPairCFHG2 q₀ q₁ G₁ G₂)` and
`pairCFHG q₀ q₁ G₁ G₂` on hyperlanguage nonemptiness. -/
theorem decodeEncCFHG2_mkEncPair_hat_lang (q₀ q₁ : Bool) (G₁ G₂ : GreibCFG ℕ (Option ℕ)) :
    (decodeEncCFHG2 (mkEncPairCFHG2 q₀ q₁ G₁ G₂)).hat.language =
      (pairCFHG q₀ q₁ G₁ G₂).hat.language := by
  have hrules :
      ((mkEncPairCFHG2 q₀ q₁ G₁ G₂).2.2.map fun r => ⟨r.1, r.2.map decodeEnc2Sym⟩) =
      (pairConcatCFG G₁ G₂).rules.map (mapRule encNTMap id) := by
    simp only [mkEncPairCFHG2, pairConcatCFG, List.map_cons, List.map_append, List.map_map]
    congr 1
    · congr 1
      · apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply, encodePairRuleLeft, mapRule, encNTMap, List.map_map]
        congr 1
        apply List.map_congr_left
        intro s _
        cases s <;> rfl
      · apply List.map_congr_left
        intro r _
        simp only [Function.comp_apply, encodePairRuleRight, mapRule, encNTMap, List.map_map]
        congr 1
        apply List.map_congr_left
        intro s _
        cases s <;> rfl
  change (greibToMathlib
      { start := 0
        rules := (mkEncPairCFHG2 q₀ q₁ G₁ G₂).2.2.map fun r => ⟨r.1, r.2.map decodeEnc2Sym⟩ }).language =
      (greibToMathlib (pairConcatCFG G₁ G₂)).language
  rw [← greib_lang_eq_mathlib, ← greib_lang_eq_mathlib, hrules]
  exact greibCFG_lang_mapNT encNTMap encNTMap_injective (pairConcatCFG G₁ G₂)

/-- Helper: two CFHGs with identical `k = 2`, `quants`, and `hat.language` have equal
hyperlanguage. -/
theorem hyperlanguage_eq_of_eq_fields {T : Type*} (k : ℕ) (q : Fin k → Bool)
    (h₁ h₂ : ContextFreeGrammar (Fin k → Option T)) (hl : h₁.language = h₂.language) :
    hyperlanguage ⟨k, q, h₁⟩ = hyperlanguage ⟨k, q, h₂⟩ := by
  have hsat : ∀ L qs u, sat ⟨k, q, h₁⟩ L qs u ↔ sat ⟨k, q, h₂⟩ L qs u := by
    intro L qs
    induction qs with
    | nil => intro u; simp [sat, hatLanguage, hl]
    | cons b qs ih =>
      intro u
      cases b <;> simp only [sat, ih]
  ext L
  simp [hyperlanguage, derives, hsat]

/-- The set of encoded `∀∃` CFHGs with nonempty hyperlanguage. -/
def ForallExistsCFHGNonempty : Set EncCFHG2 :=
  { e | IsForallExists (decodeEncCFHG2 e) ∧ (hyperlanguage (decodeEncCFHG2 e)).Nonempty }

/-- The set of encoded `∃∀` CFHGs with nonempty hyperlanguage. -/
def ExistsForallCFHGNonempty : Set EncCFHG2 :=
  { e | IsExistsForall (decodeEncCFHG2 e) ∧ (hyperlanguage (decodeEncCFHG2 e)).Nonempty }

/-- Helper: constructing the `EncCFHG2` reduction from a `Nat.Partrec.Code` via the universal
`2`-counter / `2`-Tag system is primitive recursive because `tagEvenCFG` and `tagOddBaseRules`
are fixed constants and only the two start rules depend on `enc c`. -/
private theorem exists_primrec_reduction_to_pairCFHG (q₀ q₁ : Bool)
    (hiff : ∀ (G₁ G₂ : GreibCFG ℕ (Option ℕ)),
      (hyperlanguage (pairCFHG q₀ q₁ G₁ G₂)).Nonempty ↔ (lang G₁ ∩ lang G₂).Nonempty) :
    ∃ f : Nat.Partrec.Code → EncCFHG2,
      Primrec f ∧
      ∀ c : Nat.Partrec.Code,
        (f c).1 = (q₀, q₁) ∧
        ((hyperlanguage (decodeEncCFHG2 (f c))).Nonempty ↔ (c.eval 0).Dom) := by
  obtain ⟨U, hU⟩ := exists_universal_two_counter
  let T_U : TagSystem 2 := compile2CMTo2Tag U
  let B_U : ℕ := tagAlphabetBound T_U
  let enc : Nat.Partrec.Code → List ℕ :=
    fun c => encodeTagCfg U (mkCfg2 0 (2 ^ Encodable.encode c) 0)
  have henc_prim : Primrec enc := by
    have h2pow : Primrec (fun n : ℕ => 2 ^ n) :=
      (Primrec.nat_rec₁ 1
        (f := fun _ acc => 2 * acc)
        (Primrec.comp Primrec.nat_mul (Primrec.pair (Primrec.const 2) Primrec.snd))).of_eq
        fun n => by
          induction n with
          | zero => rfl
          | succ n ih =>
            show 2 * Nat.rec 1 (fun _ acc => 2 * acc) n = 2 ^ (n + 1)
            rw [ih, pow_succ']
    have hpow2 : Primrec (fun c : Nat.Partrec.Code => 2 ^ (2 ^ Encodable.encode c)) :=
      h2pow.comp (h2pow.comp Primrec.encode)
    have hrep : Primrec (fun c : Nat.Partrec.Code =>
        repList (2 ^ (2 ^ Encodable.encode c)) [tagSym 0 1, 0]) :=
      (primrec_repList_fixed [tagSym 0 1, 0]).comp hpow2
    have hraw : Primrec (fun c : Nat.Partrec.Code =>
        ([tagSym 0 0, 0] ++ repList (2 ^ (2 ^ Encodable.encode c)) [tagSym 0 1, 0]) ++
          ([tagSym 0 2, 0] ++ [tagSym 0 3, 0])) :=
      Primrec.list_append.comp
        (Primrec.list_append.comp (Primrec.const [tagSym 0 0, 0]) hrep)
        (Primrec.const ([tagSym 0 2, 0] ++ [tagSym 0 3, 0]))
    refine hraw.of_eq fun c => ?_
    simp [enc, encodeTagCfg, mkCfg2, List.append_assoc]
  have henc_lt : ∀ c : Nat.Partrec.Code, ∀ x ∈ enc c, x < B_U := by
    have hrep_mem : ∀ n (l : List ℕ) x, x ∈ repList n l → x ∈ l := fun n l x => by
      induction n with
      | zero => intro h; cases h
      | succ _ ih => intro h; exact (List.mem_append.mp h).elim id ih
    intro c x hx
    simp only [enc, encodeTagCfg, mkCfg2, Nat.zero_min, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    have h5 : x < 5 := by
      rcases hx with (((rfl | rfl) | h1) | (rfl | rfl)) | h2
      · decide
      · decide
      · rcases List.mem_cons.mp (hrep_mem _ _ _ h1) with rfl | h1'
        · decide
        · rcases List.mem_singleton.mp h1' with rfl; decide
      · decide
      · decide
      · rcases List.mem_cons.mp (hrep_mem _ _ _ h2) with rfl | h2'
        · decide
        · rcases List.mem_singleton.mp h2' with rfl; decide
    have hB5 : 5 < B_U := by unfold B_U tagAlphabetBound; omega
    omega
  let fixedEven : List (ℕ × List (ℕ ⊕ (Option (Option ℕ) × Option (Option ℕ)))) :=
    (tagEvenCFG T_U B_U).rules.map encodePairRuleLeft
  let fixedOddTail : List (ℕ × List (ℕ ⊕ (Option (Option ℕ) × Option (Option ℕ)))) :=
    (tagOddBaseRules T_U B_U).map encodePairRuleRight
  let mapWordToSym : List ℕ → List (ℕ ⊕ (Option (Option ℕ) × Option (Option ℕ))) :=
    fun w => w.map fun a => Sum.inr (none, some (some a))
  have hmap_prim : Primrec mapWordToSym := by
    have hsym : Primrec (fun a : ℕ =>
        (Sum.inr (none, some (some a)) : ℕ ⊕ (Option (Option ℕ) × Option (Option ℕ)))) :=
      Primrec.sumInr.comp ((Primrec.const (none : Option (Option ℕ))).pair
        (Primrec.option_some.comp (Primrec.option_some.comp Primrec.id)))
    exact Primrec.list_map Primrec.id (hsym.comp Primrec.snd)
  let f : Nat.Partrec.Code → EncCFHG2 := fun c =>
    let wSyms := mapWordToSym (enc c)
    let r0 : ℕ × List (ℕ ⊕ (Option (Option ℕ) × Option (Option ℕ))) := (2, wSyms)
    let r1 : ℕ × List (ℕ ⊕ (Option (Option ℕ) × Option (Option ℕ))) :=
      (2, wSyms ++ [Sum.inr (none, some none), Sum.inl 4])
    ((q₀, q₁), 0, (0, [Sum.inl 1, Sum.inl 2]) :: (fixedEven ++ (r0 :: r1 :: fixedOddTail)))
  have hf_prim : Primrec f := by
    have hw : Primrec (fun c => mapWordToSym (enc c)) := hmap_prim.comp henc_prim
    have hr0 : Primrec (fun c => (2, mapWordToSym (enc c))) := (Primrec.const 2).pair hw
    have hr1 : Primrec (fun c =>
        (2, mapWordToSym (enc c) ++ [Sum.inr (none, some none), Sum.inl 4])) :=
      (Primrec.const 2).pair
        (Primrec.list_append.comp hw (Primrec.const [Sum.inr (none, some none), Sum.inl 4]))
    have hbody : Primrec (fun c =>
        (0, [Sum.inl 1, Sum.inl 2]) ::
          (fixedEven ++ ((2, mapWordToSym (enc c)) ::
            (2, mapWordToSym (enc c) ++ [Sum.inr (none, some none), Sum.inl 4]) ::
            fixedOddTail))) :=
      Primrec.list_cons.comp
        (Primrec.const (0, [Sum.inl 1, Sum.inl 2]))
        (Primrec.list_append.comp (Primrec.const fixedEven)
          (Primrec.list_cons.comp hr0
            (Primrec.list_cons.comp hr1 (Primrec.const fixedOddTail))))
    exact (Primrec.const (q₀, q₁)).pair ((Primrec.const 0).pair hbody)
  refine ⟨f, hf_prim, fun c => ⟨rfl, ?_⟩⟩
  have hf_eq : f c = mkEncPairCFHG2 q₀ q₁ (tagEvenCFG T_U B_U) (tagOddCFG T_U B_U (enc c)) := by
    simp only [f, mkEncPairCFHG2, fixedEven, fixedOddTail, tagOddCFG, tagEvenCFG,
      List.map_cons, encodePairRuleRight, mapWordToSym, List.map_append, List.map_map]
    rfl
  rw [hf_eq]
  have hhl : hyperlanguage (decodeEncCFHG2
      (mkEncPairCFHG2 q₀ q₁ (tagEvenCFG T_U B_U) (tagOddCFG T_U B_U (enc c)))) =
      hyperlanguage (pairCFHG q₀ q₁ (tagEvenCFG T_U B_U) (tagOddCFG T_U B_U (enc c))) := by
    exact hyperlanguage_eq_of_eq_fields 2 (fun i => if i.val = 0 then q₀ else q₁) _ _
      (decodeEncCFHG2_mkEncPair_hat_lang q₀ q₁ (tagEvenCFG T_U B_U) (tagOddCFG T_U B_U (enc c)))
  rw [hhl, hiff, ← tagHaltsFrom_iff_cfg_inter_nonempty T_U B_U (enc c) (henc_lt c)
    (tagRule_lt_bound T_U)]
  rw [← minsky2CM_to_2tag_simulation U (mkCfg2 0 (2 ^ Encodable.encode c) 0), hU c]

/-- **Frenkel–Sheinvald (GandALF 2022, Theorem 16 — `∀∃` Undecidability):**
The nonemptiness problem `ForallExistsCFHGNonempty` for `∀∃` context-free hypergrammars is
undecidable (`¬ ComputablePred ForallExistsCFHGNonempty`). -/
theorem forall_exists_cfhg_nonempty_undecidable :
    ¬ ComputablePred ForallExistsCFHGNonempty := by
  intro hcomp
  obtain ⟨f, hf, hspec⟩ := exists_primrec_reduction_to_pairCFHG false true
    (fun G₁ G₂ => (forallExistsPair_nonempty_iff G₁ G₂).2)
  obtain ⟨d, hd⟩ := hcomp
  have hhalt : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    classical
    refine ⟨inferInstance, (hd.comp hf.to_comp).of_eq fun c => ?_⟩
    simp only [decide_eq_decide]
    obtain ⟨hq, hne⟩ := hspec c
    have hfe : IsForallExists (decodeEncCFHG2 (f c)) := by
      refine ⟨rfl, ?_⟩
      simp [decodeEncCFHG2, hq, List.ofFn_succ]
    change (IsForallExists (decodeEncCFHG2 (f c)) ∧ (hyperlanguage (decodeEncCFHG2 (f c))).Nonempty) ↔
      (c.eval 0).Dom
    exact ⟨fun h => hne.mp h.2, fun h => ⟨hfe, hne.mpr h⟩⟩
  exact ComputablePred.halting_problem 0 hhalt

/-- **Frenkel–Sheinvald (GandALF 2022, Theorem 16 — `∃∀` Undecidability):**
The nonemptiness problem `ExistsForallCFHGNonempty` for `∃∀` context-free hypergrammars is
undecidable (`¬ ComputablePred ExistsForallCFHGNonempty`). -/
theorem exists_forall_cfhg_nonempty_undecidable :
    ¬ ComputablePred ExistsForallCFHGNonempty := by
  intro hcomp
  obtain ⟨f, hf, hspec⟩ := exists_primrec_reduction_to_pairCFHG true false
    (fun G₁ G₂ => (existsForallPair_nonempty_iff G₁ G₂).2)
  obtain ⟨d, hd⟩ := hcomp
  have hhalt : ComputablePred (fun c : Nat.Partrec.Code => (c.eval 0).Dom) := by
    classical
    refine ⟨inferInstance, (hd.comp hf.to_comp).of_eq fun c => ?_⟩
    simp only [decide_eq_decide]
    obtain ⟨hq, hne⟩ := hspec c
    have hef : IsExistsForall (decodeEncCFHG2 (f c)) := by
      refine ⟨rfl, ?_⟩
      simp [decodeEncCFHG2, hq, List.ofFn_succ]
    change (IsExistsForall (decodeEncCFHG2 (f c)) ∧ (hyperlanguage (decodeEncCFHG2 (f c))).Nonempty) ↔
      (c.eval 0).Dom
    exact ⟨fun h => hne.mp h.2, fun h => ⟨hef, hne.mpr h⟩⟩
  exact ComputablePred.halting_problem 0 hhalt

/-- Concrete positive/negative witness on `sampleHalting2Tag` and `sampleLoop2Tag` from
`PNP.Minsky61PostTagUndecidabilityTheorem`: the compiled `∀∃` and `∃∀` CFHGs are nonempty for
`sampleHalting2Tag` on `[0, 1, 2, 1]` and empty for `sampleLoop2Tag` on `[0, 0]`. -/
theorem witness_2tag_cfhg_halting_vs_loop :
    let B₁ := tagAlphabetBound sampleHalting2Tag
    let B₂ := tagAlphabetBound sampleLoop2Tag
    (hyperlanguage (pairCFHG false true (tagEvenCFG sampleHalting2Tag B₁)
      (tagOddCFG sampleHalting2Tag B₁ [0, 1, 2, 1]))).Nonempty ∧
    (hyperlanguage (pairCFHG true false (tagEvenCFG sampleHalting2Tag B₁)
      (tagOddCFG sampleHalting2Tag B₁ [0, 1, 2, 1]))).Nonempty ∧
    ¬ (hyperlanguage (pairCFHG false true (tagEvenCFG sampleLoop2Tag B₂)
      (tagOddCFG sampleLoop2Tag B₂ [0, 0]))).Nonempty ∧
    ¬ (hyperlanguage (pairCFHG true false (tagEvenCFG sampleLoop2Tag B₂)
      (tagOddCFG sampleLoop2Tag B₂ [0, 0]))).Nonempty := by
  dsimp only
  have hH : TagHaltsFrom sampleHalting2Tag [0, 1, 2, 1] :=
    ⟨3, [1], sampleHalting2Tag_trace⟩
  have hL : ¬ TagHaltsFrom sampleLoop2Tag [0, 0] := sampleLoop2Tag_never_halts.2
  have hb1 : ∀ c ∈ ([0, 1, 2, 1] : List ℕ), c < tagAlphabetBound sampleHalting2Tag := by
    intro c hc; unfold tagAlphabetBound
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> omega
  have hb2 : ∀ c ∈ ([0, 0] : List ℕ), c < tagAlphabetBound sampleLoop2Tag := by
    intro c hc; unfold tagAlphabetBound
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> omega
  rw [(forallExistsPair_nonempty_iff _ _).2, (existsForallPair_nonempty_iff _ _).2,
    (forallExistsPair_nonempty_iff _ _).2, (existsForallPair_nonempty_iff _ _).2,
    ← tagHaltsFrom_iff_cfg_inter_nonempty sampleHalting2Tag _ [0, 1, 2, 1] hb1 (tagRule_lt_bound _),
    ← tagHaltsFrom_iff_cfg_inter_nonempty sampleLoop2Tag _ [0, 0] hb2 (tagRule_lt_bound _)]
  exact ⟨hH, hH, hL, hL⟩

end PNP.ContextFreeHypergrammarCore
