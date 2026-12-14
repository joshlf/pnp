/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.MF71AutomataSuccinctnessCore
import PNP.Brzoz64ExtendedRegexDerivCore
import PNP.MLS19PermRegexOptimalityCore
import PNP.MLS19StirlingRobbinsGrowthCore
import PNP.MLS19PermRegexBoundsAndOptTheorem

/-!
# Optimal Regular Expressions for Permutations — Unified Atlas (Molina Lovett–Shallit 2019)

Unified zero-black-box, zero-`MeasureTheory` atlas packaging every definition, lemma, non-asymptotic
bound, sharpness control, cross-anchor bridge, and exact optimality theorem from Antonio Molina
Lovett and Jeffrey Shallit, *Optimal Regular Expressions for Permutations*, 46th International
Colloquium on Automata, Languages, and Programming (*ICALP 2019*), LIPIcs Vol. 132, Art. 121,
pp. 121:1–121:12 (`https://doi.org/10.4230/LIPIcs.ICALP.2019.121`,
`https://doi.org/10.48550/arXiv.1812.06347`):

1. **`MF71AutomataSuccinctnessCore` bridges (`Section 1`):** transfers exact alphabetic-length
   optimality (`f(n)`) and non-asymptotic growth (`0.195 g_{α_lo}(n)` and `n 2^{n-1}`) directly to
   structural AST size `MF71AutomataSuccinctnessCore.regexSize`.
2. **`Brzoz64ExtendedRegexDerivCore` classical-fragment bridge and complement separation
   (`Section 2`):** embeds classical Kleene expressions bidirectionally into the complement- and
   intersection-free fragment `IsClassicalExtRegex` of `Brzoz64.ExtRegex`, proving `R_n` achieves
   exact minimum alphabetic length over all classical `ExtRegex` specifications of `P_n`, while
   explicitly constructing a `4n^2 + n`-length extended expression `permComplExtRegex n` using
   `.compl` that recognizes `P_n` (yielding `105 < 190 = f(5)` at `n = 5` and certifying why
   Theorem 3 applies strictly to the classical fragment).
3. **Consolidated boundary and sharpness controls (`Section 3`):** packages the OEIS A320460
   table `f(1..10)`, power-of-two closed form, `∅* · 0` structural witness, `n = 16` and
   `C = 196/1000` Theorem 7 counterexamples, `n = 11` Lemma 1 threshold witness, `C(4, 2)` /
   `C(8, 2)` binomial-guard counterexamples, and the `n = 5` `.compl` separation.
4. **Master Atlas Theorem (`Section 4`):** `mls19_perm_regex_optimality_atlas` bundling Lemmas 1–2,
   Theorem 3, Robbins Stirling equation `(6)`, Lemmas 4–6, Theorem 7, Lemma 8, and both cross-anchor
   bridges in one unified statement.
-/

set_option autoImplicit false

namespace PNP.MLS19PermRegexOptimalityAtlas

open scoped Computability
open PNP.MF71AutomataSuccinctnessCore
open PNP.Brzoz64ExtendedRegexDerivCore
open PNP.MLS19PermRegexOptimalityCore
open PNP.MLS19StirlingRobbinsGrowthCore
open PNP.MLS19PermRegexBoundsAndOptTheorem

/-! ## Section 1: `MF71AutomataSuccinctnessCore` Cross-Anchor Bridges -/

/-- Every Kleene regular expression specifying `P_n` (`n ≥ 1`) has structural AST size
`MF71.regexSize E` at least `f(n)`, at least `n * 2^{n - 1}`, and at least
`0.195 * g_{α_lo}(n)`. -/
theorem perm_mf71_regexSize_lower_bound {n : ℕ} (hn : 1 ≤ n)
    (E : RegularExpression (Fin n)) (hE : E.matches' = permLangFin n) :
    permOptLen n ≤ regexSize E ∧
    n * 2 ^ (n - 1) ≤ regexSize E ∧
    (195 / 1000 : ℝ) * growthG alphaLo n ≤ (regexSize E : ℝ) := by
  have hopt := (mls19_perm_regex_optimal hn).2.2 E hE
  rw [(mls19_perm_regex_optimal hn).2.1] at hopt
  have hsz : permOptLen n ≤ regexSize E := hopt.trans (alphLen_le_regexSize E)
  have hagr : n * 2 ^ (n - 1) ≤ regexSize E := (permOptLen_ge_mul_two_pow hn).trans hsz
  have hreal : (permOptLen n : ℝ) ≤ (regexSize E : ℝ) := by exact_mod_cast hsz
  exact ⟨hsz, hagr, (mls19_thm7_lower hn).trans hreal⟩

/-! ## Section 2: `Brzoz64ExtendedRegexDerivCore` Classical Fragment and `.compl` Separation -/

/-- Alphabetic length of a `Brzoz64.ExtRegex`: counts `.char` occurrences across all constructors. -/
def extRegexAlphLen {α : Type} : ExtRegex α → ℕ
  | .zero => 0
  | .one => 0
  | .char _ => 1
  | .add r s => extRegexAlphLen r + extRegexAlphLen s
  | .mul r s => extRegexAlphLen r + extRegexAlphLen s
  | .star r => extRegexAlphLen r
  | .inter r s => extRegexAlphLen r + extRegexAlphLen s
  | .compl r => extRegexAlphLen r

/-- `extRegexAlphLen` is always bounded above by `ExtRegex.astSize`. -/
theorem extRegexAlphLen_le_astSize {α : Type} (r : ExtRegex α) :
    extRegexAlphLen r ≤ r.astSize := by
  induction r with
  | zero => simp [extRegexAlphLen, ExtRegex.astSize]
  | one => simp [extRegexAlphLen, ExtRegex.astSize]
  | char _ => simp [extRegexAlphLen, ExtRegex.astSize]
  | add _ _ ih₁ ih₂ => simp only [extRegexAlphLen, ExtRegex.astSize]; omega
  | mul _ _ ih₁ ih₂ => simp only [extRegexAlphLen, ExtRegex.astSize]; omega
  | star _ ih => simp only [extRegexAlphLen, ExtRegex.astSize]; omega
  | inter _ _ ih₁ ih₂ => simp only [extRegexAlphLen, ExtRegex.astSize]; omega
  | compl _ ih => simp only [extRegexAlphLen, ExtRegex.astSize]; omega

/-- Predicate selecting the classical (complement- and intersection-free) Kleene fragment of
`Brzoz64.ExtRegex`. -/
inductive IsClassicalExtRegex {α : Type} : ExtRegex α → Prop
  | zero : IsClassicalExtRegex .zero
  | one : IsClassicalExtRegex .one
  | char (a : α) : IsClassicalExtRegex (.char a)
  | add {r s : ExtRegex α} :
      IsClassicalExtRegex r → IsClassicalExtRegex s → IsClassicalExtRegex (.add r s)
  | mul {r s : ExtRegex α} :
      IsClassicalExtRegex r → IsClassicalExtRegex s → IsClassicalExtRegex (.mul r s)
  | star {r : ExtRegex α} : IsClassicalExtRegex r → IsClassicalExtRegex (.star r)

/-- Exact embedding of Mathlib `RegularExpression α` into `Brzoz64.ExtRegex α`. -/
def toExtRegex {α : Type} : RegularExpression α → ExtRegex α
  | .zero => .zero
  | .epsilon => .one
  | .char a => .char a
  | .plus r₁ r₂ => .add (toExtRegex r₁) (toExtRegex r₂)
  | .comp r₁ r₂ => .mul (toExtRegex r₁) (toExtRegex r₂)
  | .star r => .star (toExtRegex r)

/-- Every image of `toExtRegex` lies in the classical fragment `IsClassicalExtRegex`. -/
theorem toExtRegex_isClassical {α : Type} (r : RegularExpression α) :
    IsClassicalExtRegex (toExtRegex r) := by
  induction r with
  | zero => exact .zero
  | epsilon => exact .one
  | char a => exact .char a
  | plus _ _ ih₁ ih₂ => exact .add ih₁ ih₂
  | comp _ _ ih₁ ih₂ => exact .mul ih₁ ih₂
  | star _ ih => exact .star ih

/-- `toExtRegex` preserves alphabetic length identically. -/
theorem toExtRegex_alphLen {α : Type} (r : RegularExpression α) :
    extRegexAlphLen (toExtRegex r) = alphLen r := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char _ => rfl
  | plus _ _ ih₁ ih₂ => simp [toExtRegex, extRegexAlphLen, ih₁, ih₂]
  | comp _ _ ih₁ ih₂ => simp [toExtRegex, extRegexAlphLen, ih₁, ih₂]
  | star _ ih => simp [toExtRegex, extRegexAlphLen, ih]

/-- `toExtRegex` preserves denotational language semantics word-for-word. -/
theorem toExtRegex_language {α : Type} (r : RegularExpression α) :
    (toExtRegex r).language = r.matches' := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char _ => rfl
  | plus r₁ r₂ ih₁ ih₂ =>
    ext w
    change w ∈ (toExtRegex r₁).language ∨ w ∈ (toExtRegex r₂).language ↔
      w ∈ r₁.matches' ∨ w ∈ r₂.matches'
    rw [ih₁, ih₂]
  | comp r₁ r₂ ih₁ ih₂ =>
    rw [toExtRegex, ExtRegex.language_mul, ih₁, ih₂, RegularExpression.comp_def,
      RegularExpression.matches'_mul]
  | star r ih =>
    rw [toExtRegex, ExtRegex.language_star, ih, RegularExpression.matches'_star]

/-- Translation from `Brzoz64.ExtRegex` to Mathlib `RegularExpression α`, exact on the classical
fragment `IsClassicalExtRegex` (and mapping non-classical `.inter`/`.compl` nodes to `.zero`). -/
def ofClassicalExtRegex {α : Type} : ExtRegex α → RegularExpression α
  | .zero => .zero
  | .one => .epsilon
  | .char a => .char a
  | .add r s => .plus (ofClassicalExtRegex r) (ofClassicalExtRegex s)
  | .mul r s => .comp (ofClassicalExtRegex r) (ofClassicalExtRegex s)
  | .star r => .star (ofClassicalExtRegex r)
  | .inter _ _ => .zero
  | .compl _ => .zero

/-- `ofClassicalExtRegex` preserves alphabetic length identically on classical expressions. -/
theorem ofClassicalExtRegex_alphLen {α : Type} {r : ExtRegex α} (hr : IsClassicalExtRegex r) :
    alphLen (ofClassicalExtRegex r) = extRegexAlphLen r := by
  induction hr with
  | zero => rfl
  | one => rfl
  | char _ => rfl
  | add _ _ ih₁ ih₂ => simp [ofClassicalExtRegex, extRegexAlphLen, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [ofClassicalExtRegex, extRegexAlphLen, ih₁, ih₂]
  | star _ ih => simp [ofClassicalExtRegex, extRegexAlphLen, ih]

/-- `ofClassicalExtRegex` preserves denotational language semantics word-for-word on classical
expressions. -/
theorem ofClassicalExtRegex_matches' {α : Type} {r : ExtRegex α} (hr : IsClassicalExtRegex r) :
    (ofClassicalExtRegex r).matches' = r.language := by
  induction hr with
  | zero => rfl
  | one => rfl
  | char _ => rfl
  | add _ _ ih₁ ih₂ =>
    ext w
    change w ∈ (ofClassicalExtRegex _).matches' ∨ w ∈ (ofClassicalExtRegex _).matches' ↔
      w ∈ ExtRegex.language _ ∨ w ∈ ExtRegex.language _
    rw [ih₁, ih₂]
  | mul _ _ ih₁ ih₂ =>
    rw [ofClassicalExtRegex, RegularExpression.comp_def, RegularExpression.matches'_mul,
      ih₁, ih₂, ExtRegex.language_mul]
  | star _ ih =>
    rw [ofClassicalExtRegex, RegularExpression.matches'_star, ih, ExtRegex.language_star]

/-- **Exact Optimality on the Classical Fragment of `Brzoz64.ExtRegex`:** for every `n ≥ 1`,
`toExtRegex (permRegexFin n)` is classical, recognizes `P_n`, has alphabetic length `f(n)`, and
minimizes `extRegexAlphLen` (and lower-bounds `astSize`) over every classical `ExtRegex (Fin n)`
recognizing `P_n`. -/
theorem mls19_brzoz64_classical_fragment_optimal {n : ℕ} (hn : 1 ≤ n) :
    IsClassicalExtRegex (toExtRegex (permRegexFin n)) ∧
    (toExtRegex (permRegexFin n)).language = permLangFin n ∧
    extRegexAlphLen (toExtRegex (permRegexFin n)) = permOptLen n ∧
    ∀ r : ExtRegex (Fin n), IsClassicalExtRegex r → r.language = permLangFin n →
      permOptLen n ≤ extRegexAlphLen r ∧ permOptLen n ≤ r.astSize := by
  refine ⟨toExtRegex_isClassical _, ?_, ?_, ?_⟩
  · rw [toExtRegex_language, permRegexFin_matches' hn]
  · rw [toExtRegex_alphLen, permRegexFin_alphLen hn]
  · intro r hr hlang
    have hmatch : (ofClassicalExtRegex r).matches' = permLangFin n := by
      rw [ofClassicalExtRegex_matches' hr, hlang]
    have hopt := (mls19_perm_regex_optimal hn).2.2 (ofClassicalExtRegex r) hmatch
    rw [(mls19_perm_regex_optimal hn).2.1, ofClassicalExtRegex_alphLen hr] at hopt
    exact ⟨hopt, hopt.trans (extRegexAlphLen_le_astSize r)⟩

/-- Disjunction of a list of extended regular expressions via `.add`. -/
def extSum {α : Type} : List (ExtRegex α) → ExtRegex α
  | [] => .zero
  | r :: rs => .add r (extSum rs)

/-- `extRegexAlphLen` of `extSum rs` equals the sum of alphabetic lengths of its summands. -/
theorem extRegexAlphLen_extSum {α : Type} (rs : List (ExtRegex α)) :
    extRegexAlphLen (extSum rs) = (rs.map extRegexAlphLen).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [extSum, extRegexAlphLen, ih]

/-- Membership in `(extSum rs).lang` is equivalent to membership in some summand. -/
theorem mem_lang_extSum {α : Type} (rs : List (ExtRegex α)) (w : List α) :
    w ∈ (extSum rs).lang ↔ ∃ r ∈ rs, w ∈ r.lang := by
  induction rs with
  | nil => simp [extSum]
  | cons r rs ih =>
    simp only [extSum, ExtRegex.lang_add, Set.mem_union, ih, List.mem_cons]
    constructor
    · rintro (hr | ⟨t, ht, hw⟩)
      · exact ⟨r, Or.inl rfl, hr⟩
      · exact ⟨t, Or.inr ht, hw⟩
    · rintro ⟨t, rfl | ht, hw⟩
      · exact Or.inl hw
      · exact Or.inr ⟨t, ht, hw⟩

/-- Extended regular expression `Σ*` matching all words over `Fin n`, with alphabetic length `n`. -/
def sigmaStarExt (n : ℕ) : ExtRegex (Fin n) :=
  .star (extSum ((List.finRange n).map ExtRegex.char))

/-- `sigmaStarExt n` has alphabetic length `n`. -/
theorem extRegexAlphLen_sigmaStarExt (n : ℕ) :
    extRegexAlphLen (sigmaStarExt n) = n := by
  change extRegexAlphLen (extSum ((List.finRange n).map ExtRegex.char)) = n
  rw [extRegexAlphLen_extSum, List.map_map]
  have hcongr : List.map (extRegexAlphLen ∘ ExtRegex.char) (List.finRange n) =
      List.map (fun _ => 1) (List.finRange n) :=
    List.map_congr_left (fun _ _ => rfl)
  rw [hcongr, List.map_const', List.sum_replicate_nat, List.length_finRange, mul_one]

/-- Every word over `Fin n` belongs to `(sigmaStarExt n).lang`. -/
theorem mem_lang_sigmaStarExt (n : ℕ) (w : List (Fin n)) :
    w ∈ (sigmaStarExt n).lang := by
  rw [sigmaStarExt, ExtRegex.mem_lang_star]
  refine ⟨w.map (fun a => [a]), ?_, ?_⟩
  · induction w with
    | nil => rfl
    | cons a ws ih => rw [List.map_cons, List.flatten_cons, ← ih]; rfl
  · intro u hu
    rw [List.mem_map] at hu
    obtain ⟨a, _, rfl⟩ := hu
    rw [mem_lang_extSum]
    exact ⟨ExtRegex.char a, List.mem_map_of_mem (List.mem_finRange a), rfl⟩

/-- Extended regular expression `(Σ \ {a})*` matching all words over `Fin n` omitting `a`. -/
def omitCharStarExt (n : ℕ) (a : Fin n) : ExtRegex (Fin n) :=
  .star (extSum (((List.finRange n).filter (fun b => decide (b ≠ a))).map ExtRegex.char))

/-- `omitCharStarExt n a` has alphabetic length `n - 1` when `1 ≤ n`. -/
theorem extRegexAlphLen_omitCharStarExt (n : ℕ) (a : Fin n) :
    extRegexAlphLen (omitCharStarExt n a) = n - 1 := by
  simp only [omitCharStarExt, extRegexAlphLen, extRegexAlphLen_extSum, List.map_map]
  set fl := (List.finRange n).filter (fun b => decide (b ≠ a))
  have hcongr : List.map (extRegexAlphLen ∘ ExtRegex.char) fl = List.map (fun _ => 1) fl :=
    List.map_congr_left (fun _ _ => rfl)
  rw [hcongr, List.map_const', List.sum_replicate_nat, mul_one]
  have hnd : fl.Nodup := (List.nodup_finRange n).filter _
  have hset : fl.toFinset = (Finset.univ : Finset (Fin n)).erase a := by
    ext b
    simp [fl]
  rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_erase_of_mem (Finset.mem_univ a),
      Finset.card_univ, Fintype.card_fin]

/-- `w ∈ (omitCharStarExt n a).lang` iff `a ∉ w`. -/
theorem mem_lang_omitCharStarExt (n : ℕ) (a : Fin n) (w : List (Fin n)) :
    w ∈ (omitCharStarExt n a).lang ↔ a ∉ w := by
  rw [omitCharStarExt, ExtRegex.mem_lang_star]
  constructor
  · rintro ⟨L, rfl, hL⟩ hmem
    rw [List.mem_flatten] at hmem
    obtain ⟨u, huL, hau⟩ := hmem
    have hu := hL u huL
    rw [mem_lang_extSum] at hu
    obtain ⟨r, hr, hru⟩ := hu
    rw [List.mem_map] at hr
    obtain ⟨b, hb, rfl⟩ := hr
    have hu_eq : u = [b] := hru
    subst hu_eq
    simp only [List.mem_singleton] at hau
    rw [List.mem_filter] at hb
    exact of_decide_eq_true hb.2 hau.symm
  · intro ha
    refine ⟨w.map (fun b => [b]), ?_, ?_⟩
    · clear ha
      induction w with
      | nil => rfl
      | cons b ws ih => rw [List.map_cons, List.flatten_cons, ← ih]; rfl
    · intro u hu
      rw [List.mem_map] at hu
      obtain ⟨b, hbw, rfl⟩ := hu
      rw [mem_lang_extSum]
      refine ⟨ExtRegex.char b, List.mem_map_of_mem ?_, rfl⟩
      rw [List.mem_filter]
      exact ⟨List.mem_finRange b, decide_eq_true (fun hba => ha (hba ▸ hbw))⟩

/-- Extended regular expression `Σ* · a · Σ* · a · Σ*` matching all words containing at least two
occurrences of `a`. -/
def dupCharExt (n : ℕ) (a : Fin n) : ExtRegex (Fin n) :=
  .mul (sigmaStarExt n)
    (.mul (.char a) (.mul (sigmaStarExt n) (.mul (.char a) (sigmaStarExt n))))

/-- `dupCharExt n a` has alphabetic length `3 * n + 2`. -/
theorem extRegexAlphLen_dupCharExt (n : ℕ) (a : Fin n) :
    extRegexAlphLen (dupCharExt n a) = 3 * n + 2 := by
  simp only [dupCharExt, extRegexAlphLen, extRegexAlphLen_sigmaStarExt]
  omega

/-- Helper: a list `w` has `2 ≤ w.count a` iff `w = u ++ [a] ++ v ++ [a] ++ z`. -/
private theorem two_le_count_iff_split {α : Type} [DecidableEq α] (a : α) (w : List α) :
    2 ≤ w.count a ↔ ∃ u v z : List α, u ++ a :: (v ++ a :: z) = w := by
  induction w with
  | nil =>
    constructor
    · intro h; simp at h
    · rintro ⟨u, v, z, h⟩
      have := congrArg List.length h
      simp at this
  | cons b ws ih =>
    by_cases hba : b = a
    · subst hba
      rw [List.count_cons_self]
      constructor
      · intro hcnt
        have hmem : b ∈ ws := List.count_pos_iff.mp (by omega)
        obtain ⟨v, z, rfl⟩ := List.append_of_mem hmem
        exact ⟨[], v, z, rfl⟩
      · rintro ⟨u, v, z, h⟩
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          have hv : ws = v ++ b :: z := h.2.symm
          rw [hv, List.count_append, List.count_cons_self]
          omega
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at h
          have hws : ws = xs ++ b :: (v ++ b :: z) := h.2.symm
          have h1 : 2 ≤ ws.count b := ih.mpr ⟨xs, v, z, hws.symm⟩
          omega
    · rw [List.count_cons_of_ne hba, ih]
      constructor
      · rintro ⟨u, v, z, rfl⟩
        exact ⟨b :: u, v, z, rfl⟩
      · rintro ⟨u, v, z, h⟩
        cases u with
        | nil =>
          simp only [List.nil_append, List.cons.injEq] at h
          exact absurd h.1.symm hba
        | cons x xs =>
          simp only [List.cons_append, List.cons.injEq] at h
          exact ⟨xs, v, z, h.2⟩

/-- `w ∈ (dupCharExt n a).lang` iff `2 ≤ w.count a`. -/
theorem mem_lang_dupCharExt (n : ℕ) (a : Fin n) (w : List (Fin n)) :
    w ∈ (dupCharExt n a).lang ↔ 2 ≤ w.count a := by
  rw [two_le_count_iff_split]
  simp only [dupCharExt, ExtRegex.mem_lang_mul, ExtRegex.lang_char, Set.mem_singleton_iff]
  constructor
  · rintro ⟨u, _, _, ⟨_, rfl, _, ⟨v, _, _, ⟨_, rfl, z, _, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    exact ⟨u, v, z, by simp⟩
  · rintro ⟨u, v, z, rfl⟩
    refine ⟨u, mem_lang_sigmaStarExt n u, a :: (v ++ a :: z), ?_, rfl⟩
    refine ⟨[a], rfl, v ++ a :: z, ?_, rfl⟩
    refine ⟨v, mem_lang_sigmaStarExt n v, a :: z, ?_, rfl⟩
    exact ⟨[a], rfl, z, mem_lang_sigmaStarExt n z, rfl⟩

/-- Explicit quadratic-size extended regular expression with `.compl` recognizing `P_n` (following
Ellul et al. 2005, cited in Section 1 of Molina Lovett–Shallit 2019):
`¬(⋃_{a ∈ Fin n} ((Σ \ {a})* + Σ* a Σ* a Σ*))`. -/
def permComplExtRegex (n : ℕ) : ExtRegex (Fin n) :=
  .compl (extSum ((List.finRange n).map fun a => .add (omitCharStarExt n a) (dupCharExt n a)))

/-- `permComplExtRegex n` has exact alphabetic length `n * (4 * n + 1)` for every `n ≥ 1`. -/
theorem permComplExtRegex_alphLen {n : ℕ} (hn : 1 ≤ n) :
    extRegexAlphLen (permComplExtRegex n) = n * (4 * n + 1) := by
  simp only [permComplExtRegex, extRegexAlphLen, extRegexAlphLen_extSum, List.map_map]
  have hcongr : List.map (extRegexAlphLen ∘ fun a : Fin n =>
      ExtRegex.add (omitCharStarExt n a) (dupCharExt n a)) (List.finRange n) =
      List.map (fun _ => 4 * n + 1) (List.finRange n) := by
    refine List.map_congr_left ?_
    intro a _
    simp only [Function.comp_apply, extRegexAlphLen, extRegexAlphLen_omitCharStarExt,
      extRegexAlphLen_dupCharExt]
    omega
  rw [hcongr, List.map_const', List.sum_replicate_nat, List.length_finRange]

/-- `permComplExtRegex n` recognizes `permLangFin n` (`P_n`) exactly. -/
theorem permComplExtRegex_lang (n : ℕ) :
    (permComplExtRegex n).lang = permLangFin n := by
  ext w
  simp only [permComplExtRegex, ExtRegex.lang_compl, Set.mem_compl_iff, mem_lang_extSum,
    List.mem_map, List.mem_finRange, true_and, not_exists, not_and]
  change (∀ r, (∃ a : Fin n, ExtRegex.add (omitCharStarExt n a) (dupCharExt n a) = r) →
      w ∉ r.lang) ↔ w.Nodup ∧ w.toFinset = Finset.univ
  constructor
  · intro h
    have hall : ∀ a : Fin n, a ∈ w ∧ w.count a ≤ 1 := by
      intro a
      have hna := h _ ⟨a, rfl⟩
      simp only [ExtRegex.lang_add, Set.mem_union, mem_lang_omitCharStarExt,
        mem_lang_dupCharExt, not_or, Classical.not_not, not_le] at hna
      exact ⟨hna.1, by omega⟩
    refine ⟨List.nodup_iff_count_le_one.mpr (fun a => (hall a).2), ?_⟩
    ext a
    simp [(hall a).1]
  · rintro ⟨hnd, hset⟩ r ⟨a, rfl⟩
    simp only [ExtRegex.lang_add, Set.mem_union, mem_lang_omitCharStarExt, mem_lang_dupCharExt,
      not_or, Classical.not_not, not_le]
    have hmem : a ∈ w := by
      have : a ∈ w.toFinset := hset.symm ▸ Finset.mem_univ a
      exact List.mem_toFinset.mp this
    have hcnt : w.count a ≤ 1 := List.nodup_iff_count_le_one.mp hnd a
    exact ⟨hmem, by omega⟩

/-- **Kernel-Checked Complement Separation (`n = 5`):** `permComplExtRegex 5` specifies `P_5` using
`.compl` with alphabetic length `105 < 190 = f(5)`, certifying that Theorem 3 holds strictly for
classical Kleene regular expressions and fails once `.compl` is permitted. -/
theorem mls19_p2_1_compl_separation_n5 :
    (permComplExtRegex 5).lang = permLangFin 5 ∧
    extRegexAlphLen (permComplExtRegex 5) = 105 ∧
    extRegexAlphLen (permComplExtRegex 5) < permOptLen 5 := by
  refine ⟨permComplExtRegex_lang 5, ?_, ?_⟩
  · rw [permComplExtRegex_alphLen (by omega)]
  · rw [permComplExtRegex_alphLen (by omega), permOptLen_5]; omega

/-! ## Section 3: Consolidated Boundary and Sharpness Controls -/

/-- Consolidated suite of all concrete OEIS A320460 values and sharpness/boundary counterexamples
for Molina Lovett–Shallit (2019). -/
theorem mls19_boundary_and_sharpness_controls :
    (permOptLen 1 = 1 ∧ permOptLen 2 = 4 ∧ permOptLen 3 = 15 ∧ permOptLen 4 = 48 ∧
     permOptLen 5 = 190 ∧ permOptLen 6 = 600 ∧ permOptLen 7 = 2205 ∧ permOptLen 8 = 6720 ∧
     permOptLen 9 = 29988 ∧ permOptLen 10 = 95760) ∧
    (∀ m : ℕ, (∏ j ∈ Finset.range m, (2 ^ j).factorial) * permOptLen (2 ^ m) =
      2 ^ m * (2 ^ m).factorial) ∧
    ((RegularExpression.comp (.star .zero) (.char (0 : Fin 1))).matches' = permLangFin 1 ∧
      alphLen (RegularExpression.comp (.star .zero) (.char (0 : Fin 1))) = permOptLen 1) ∧
    ((permOptLen 16 : ℝ) < lowerCoeff 16 * growthG alphaLo 16) ∧
    ((permOptLen 32 : ℝ) <
      (196 / 1000 : ℝ) * Real.exp (1 / (3 * (32 : ℝ))) * growthG alphaLo 32) ∧
    ((permComplExtRegex 5).lang = permLangFin 5 ∧
      extRegexAlphLen (permComplExtRegex 5) < permOptLen 5) ∧
    ((195 / 1000 : ℝ) * (11 : ℝ) ^ (3 - Real.logb 2 5) < 1) ∧
    (Nat.choose 4 2 < 4 * 4 ^ (2 - 1) ∧ Nat.choose 8 2 < 8 * 4 ^ (2 - 1)) :=
  ⟨permOptLen_table_1_to_10, permOptLen_pow_two_closed_form, mls19_e1_star_empty_counterexample,
   mls19_e3_n16_lower_base_fails, mls19_e3_c196_n32_fails,
   ⟨mls19_p2_1_compl_separation_n5.1, mls19_p2_1_compl_separation_n5.2.2⟩,
   mls19_p2_2_n11_counterexample, mls19_choose_ge_mul_four_pow_counterexamples⟩

/-! ## Section 4: Master Atlas Theorem -/

/-- **Master Atlas Theorem (Molina Lovett–Shallit, ICALP 2019 — 100% Complete, Zero Black-Boxes,
Zero `MeasureTheory`):** consolidates Lemma 1 (with exact equality characterization), Lemma 2,
Theorem 3 (exact optimality of `R_n`), Robbins Stirling equation `(6)`, Lemmas 4–6, Theorem 7
(two-sided general bounds and matching power-of-two upper bound), Lemma 8, the `MF71.regexSize`
bridge, and the `Brzoz64.ExtRegex` classical-fragment optimality bridge. -/
theorem mls19_perm_regex_optimality_atlas :
    -- 1. Lemma 1 (balanced-split optimality + exact iff equality characterization).
    (∀ n k : ℕ, 1 ≤ n → 0 < k → k < n →
      permOptLen n ≤ n.choose k * (permOptLen k + permOptLen (n - k)) ∧
      (n.choose k * (permOptLen k + permOptLen (n - k)) = permOptLen n ↔
        k = n / 2 ∨ k = (n + 1) / 2)) ∧
    -- 2. Lemma 2 (minimum alphabetic length per permutation monotonicity).
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ n.factorial →
      (permOptLen n : ℝ) / (n.factorial : ℝ) ≤
        (minPermAlphLen n n.factorial : ℝ) / (n.factorial : ℝ) ∧
      (minPermAlphLen n n.factorial : ℝ) / (n.factorial : ℝ) ≤
        (minPermAlphLen n k : ℝ) / (k : ℝ)) ∧
    -- 3. Theorem 3 (divide-and-conquer R_n achieves exact minimum alphabetic length f(n)).
    (∀ n : ℕ, 1 ≤ n →
      (permRegexFin n).matches' = permLangFin n ∧
      alphLen (permRegexFin n) = permOptLen n ∧
      ∀ E : RegularExpression (Fin n), E.matches' = permLangFin n →
        alphLen (permRegexFin n) ≤ alphLen E) ∧
    -- 4. Equation (6) (zero-MeasureTheory Robbins Stirling bounds).
    (∀ n : ℕ, 1 ≤ n →
      Real.exp (1 / (12 * (n : ℝ) + 1)) * stirlingApprox n ≤ (n.factorial : ℝ) ∧
      (n.factorial : ℝ) ≤ Real.exp (1 / (12 * (n : ℝ))) * stirlingApprox n) ∧
    -- 5. Lemma 4 (Stirling convexity and MVT bounds).
    (∀ x : ℝ, 1 ≤ x →
      stirlingApprox (x + 1 / 2) ^ 2 ≤ stirlingApprox x * stirlingApprox (x + 1) ∧
      stirlingApprox x * stirlingApprox (x + 1) ≤
        Real.exp (1 / (2 * x)) * stirlingApprox (x + 1 / 2) ^ 2) ∧
    -- 6. Lemma 5 (adjacent growth-function sum bounds).
    (∀ α x : ℝ, 0 < α → (4 : ℝ) ^ α ≤ x →
      Real.exp (-1 / (2 * Real.sqrt x)) * (5 / 2) * growthG α (x + 1 / 2) ≤
        growthG α x + growthG α (x + 1) ∧
      growthG α x + growthG α (x + 1) ≤
        Real.exp (1 / (2 * Real.sqrt x)) * (5 / 2) * growthG α (x + 1 / 2)) ∧
    -- 7. Lemma 6 (exact doubling identity relating g_α and S).
    (∀ x β : ℝ, 0 < x → 0 < β →
      let α := Real.logb 2 β + 1 / 4 - Real.logb 2 Real.pi / 2
      β * (stirlingApprox (2 * x) / stirlingApprox x ^ 2) * growthG α x = growthG α (2 * x)) ∧
    -- 8. Theorem 7 (sharp non-asymptotic bounds + matching power-of-two upper bound).
    ((∀ n : ℕ, 1 ≤ n →
        (195 / 1000 : ℝ) * growthG alphaLo n ≤ (permOptLen n : ℝ) ∧
        (permOptLen n : ℝ) ≤ (1 / 4) * growthG alphaHi n) ∧
      (∀ m : ℕ, (permOptLen (2 ^ m) : ℝ) ≤ (1 / 4) * growthG alphaLo (2 ^ m))) ∧
    -- 9. Lemma 8 (f(n + 1) ≥ 3 f(n) and Agrawal-Ellul improvements).
    (∀ n : ℕ, 1 ≤ n → 3 * permOptLen n ≤ permOptLen (n + 1) ∧ n * 2 ^ (n - 1) ≤ permOptLen n) ∧
    -- 10. Cross-anchor bridges (MF71.regexSize and Brzoz64 classical fragment).
    ((∀ n : ℕ, 1 ≤ n → ∀ E : RegularExpression (Fin n), E.matches' = permLangFin n →
        permOptLen n ≤ regexSize E) ∧
      (∀ n : ℕ, 1 ≤ n → ∀ r : ExtRegex (Fin n), IsClassicalExtRegex r →
        r.language = permLangFin n → permOptLen n ≤ extRegexAlphLen r)) :=
  ⟨fun _ _ hn hk0 hkn => mls19_lemma1 hn hk0 hkn,
   fun _ _ hn hk1 hk => mls19_lemma2 hn hk1 hk,
   fun _ hn => mls19_perm_regex_optimal hn,
   fun _ hn => robbins_stirling_bounds hn,
   fun _ hx => mls19_lemma4 hx,
   fun _ _ hα hx => mls19_lemma5 hα hx,
   fun _ _ hx hβ => mls19_lemma6 hx hβ,
   mls19_thm7,
   fun _ hn => ⟨mls19_lemma8 hn, permOptLen_ge_mul_two_pow hn⟩,
   ⟨fun _ hn E hE => (perm_mf71_regexSize_lower_bound hn E hE).1,
    fun _ hn r hr hlang => ((mls19_brzoz64_classical_fragment_optimal hn).2.2.2 r hr hlang).1⟩⟩

end PNP.MLS19PermRegexOptimalityAtlas
