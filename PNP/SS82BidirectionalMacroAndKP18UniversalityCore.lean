/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Logic.Relation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.KNP23SubstringComplexityDeltaCore

/-!
# Bidirectional Macro Schemes, Universality of String Attractors, and Repetitiveness Separations

This module formalizes Storer and Szymanski's acyclic bidirectional macro schemes `b(T)`
(*J. ACM* 29(4):928–951, 1982, `doi:10.1145/322344.322346`), Kempa and Prezza's attractor
universality bound `γ(T) ≤ b(T)` (*STOC 2018*, pp. 827–840, `doi:10.1145/3188745.3188814`),
Navarro's complete dictionary-compression hierarchy
`δ(T) ≤ γ(T) ≤ b(T) ≤ z_self(T) ≤ g_rl(T) ≤ g(T)` (*ACM Comput. Surv.* 54(2):Article 25, 2021,
`doi:10.1145/3434399`; Part II, *ACM Comput. Surv.* 54(2):Article 26, 2021, `doi:10.1145/3432999`;
Kociumaka, Navarro, and Prezza, *IEEE Trans. Inform. Theory* 69(5):2796–2813, 2023,
`doi:10.1109/TIT.2022.3224382`), and Navarro, Ochoa, and Prezza's logarithmic separation
`z_self(F_k) / b(F_k) = Ω(log |F_k|)` between ordered LZ77 parsings and bidirectional macro schemes
on standard Fibonacci words (*IEEE Trans. Inform. Theory* 67(2):1008–1026, 2021,
`doi:10.1109/TIT.2020.3042746`).

## Conventions and Variant Pinning

To eliminate ambiguity between ordered LZ77 and run-length grammar conventions:
- **`z := z_self` (`lz77SelfSize`):** Self-overlapping Lempel–Ziv 77 parsing, where each copy phrase
  `(src, len)` at destination offset `dst` requires `src < dst` (`src + len` may exceed `dst`).
- **`z_no` (`lz77NoSize`):** Non-self-overlapping Lempel–Ziv 77 parsing, requiring `src + len ≤ dst`.
- **`g_rl` (`rlslpSize`) and `g` (`slpSize`):** Run-length straight-line programs and plain
  straight-line programs measured under Navarro's sum-of-RHS-lengths cost (`|A → c| = 1`,
  `|A → B₁ … Bᵣ| = r` for `r ≥ 2`, and run-length power cost `|A → B^k| = 2` for `k ≥ 2`).
- **Explicit Breakdown of `z_no ≤ g_rl` (`Section 4`):** On `T = a^{1024}` (`List.replicate 1024 a`),
  we prove `lz77NoSize (a^{1024}) = 11 > rlslpSize (a^{1024}) = 3`, whereas self-overlapping LZ77
  satisfies `lz77SelfSize (a^{1024}) = 2 ≤ 3 = rlslpSize (a^{1024})`.

## Main Results

1. **Acyclic Bidirectional Macro Schemes & `γ(T) ≤ b(T)` (`Section 1`):**
   - `MacroPhrase`, `ValidBMSAt`, `bmsSize` (`b(T)`), and `kp18_gamma_le_b`
     (`minAttractorSize T ≤ bmsSize T`).
2. **Self-Overlapping vs. Non-Self-Overlapping LZ77 (`Section 2`):**
   - `ValidLZ77SelfAt`, `ValidLZ77NoAt`, `lz77SelfSize` (`z_self(T)`), `lz77NoSize` (`z_no(T)`),
     `bms_le_lz77Self` (`b(T) ≤ z_self(T)`), and `lz77Self_le_lz77No` (`z_self(T) ≤ z_no(T)`).
3. **Run-Length Straight-Line Programs (`RLSLP`), `SLP`, and Complete Hierarchy (`Section 3`):**
   - `RLSLPRule`, `rlslpSize` (`g_rl(T)`), `slpSize` (`g(T)`), potential-telescoping traversal
     `navarro21_z_self_le_g_rl` (`z_self(T) ≤ g_rl(T)`), `rlslp_le_slp` (`g_rl(T) ≤ g(T)`), and
     `kp18_navarro21_repetitiveness_hierarchy`
     (`δ(T) ≤ γ(T) ≤ b(T) ≤ z_self(T) ≤ g_rl(T) ≤ g(T)`).
4. **Non-Self-Overlapping `z_no(a^{1024}) = 11 > g_rl(a^{1024}) = 3` Counterexample (`Section 4`):**
   - Universal exponential length cap `lz77No_length_le_two_pow_pred` (`|T| ≤ 2^{m-1}` for any
     `m`-phrase non-self-overlapping parsing, `m ≥ 1`), proving
     `lz77No_vs_rlslp_a1024_counterexample`.
5. **Fibonacci `z_self(F_k) = k - 1` vs. `b(F_k) ≤ 4` Separation (`Section 5`):**
   - 4-phrase coprime-rotation acyclic BMS `nop21_fibWord_bms_le_four` (`b(F_k) ≤ 4` for `k ≥ 5`)
     paired with Wen–Wen singular-factor uniqueness proving `nop21_fibWord_lz77Self_eq`
     (`z_self(F_k) = k - 1` for `k ≥ 3`), establishing `nop21_fibonacci_z_over_b_log_separation`.

## Prior-Art Credit

- Credits `https://github.com/google-deepmind/formal-papers`
  (`LZ77Code.lean`, `StringAttractor.lean`, `CircularAttractor.lean`) and
  `https://github.com/cslib-community/cslib-frontier` (`LZ77*` compression modules), which do not
  formalize acyclic bidirectional macro schemes `b(T)`, the `δ ≤ γ ≤ b ≤ z_self ≤ g_rl ≤ g`
  hierarchy, the `z_no(a^{1024}) = 11 > g_rl(a^{1024}) = 3` counterexample, or the Fibonacci
  `z_self / b = Ω(log n)` separation.
-/

set_option autoImplicit false

namespace PNP.SS82BidirectionalMacroAndKP18UniversalityCore

open PNP.KNP23SubstringComplexityDeltaCore

/-! ## Section 1: Acyclic Bidirectional Macro Schemes (`b(T)`) and `γ(T) ≤ b(T)` -/

/-- A phrase in a macro parsing or LZ77 parsing: either an explicit literal character `lit ch`
(length `1`) or a copy phrase `copy src len` copying `len` characters from 0-based source index
`src`. -/
inductive MacroPhrase (α : Type*) where
  | lit (ch : α) : MacroPhrase α
  | copy (src len : ℕ) : MacroPhrase α
  deriving DecidableEq, Repr

/-- Decoded character length of a single `MacroPhrase`. -/
def MacroPhrase.len {α : Type*} : MacroPhrase α → ℕ
  | .lit _ => 1
  | .copy _ len => len

/-- Validity of a suffix `ps` of an acyclic Bidirectional Macro Scheme (Storer & Szymanski 1982;
Kempa & Prezza 2018, Definition 2.1) starting at destination offset `dst` on string `T` with
acyclicity witness `depth : ℕ → ℕ`: every copy phrase copies a nonempty valid slice with strictly
decreasing `depth` at each copied character (`depth (src + t) < depth (dst + t)`). -/
def ValidBMSAt {α : Type*} (T : List α) (depth : ℕ → ℕ) :
    ℕ → List (MacroPhrase α) → Prop
  | dst, [] => dst = T.length
  | dst, .lit ch :: rest =>
      T[dst]? = some ch ∧ ValidBMSAt T depth (dst + 1) rest
  | dst, .copy src len :: rest =>
      1 ≤ len ∧ dst + len ≤ T.length ∧ src + len ≤ T.length ∧
      (∀ t < len, T[dst + t]? = T[src + t]? ∧ depth (src + t) < depth (dst + t)) ∧
      ValidBMSAt T depth (dst + len) rest

/-- Full validity of a phrase list `ps` as an acyclic Bidirectional Macro Scheme for `T`. -/
def ValidBMS {α : Type*} (T : List α) (ps : List (MacroPhrase α)) : Prop :=
  ∃ depth : ℕ → ℕ, ValidBMSAt T depth 0 ps

/-- Every valid BMS suffix starting at `dst` satisfies `dst ≤ T.length`. -/
theorem validBMSAt_dst_le {α : Type*} {T : List α} {depth : ℕ → ℕ} :
    ∀ {dst : ℕ} {ps : List (MacroPhrase α)}, ValidBMSAt T depth dst ps → dst ≤ T.length
  | _, [], h => by simp [ValidBMSAt] at h; omega
  | _, .lit _ :: _, ⟨_, hrest⟩ => by
      have h := validBMSAt_dst_le hrest; omega
  | _, .copy _ _ :: _, ⟨_, hdst, _, _, _⟩ => by omega

/-- All-literals macro parsing `T.map MacroPhrase.lit` of length `T.length`. -/
def literalPhrases {α : Type*} (T : List α) : List (MacroPhrase α) :=
  T.map MacroPhrase.lit

/-- Exact length of `literalPhrases T`. -/
@[simp]
theorem length_literalPhrases {α : Type*} (T : List α) :
    (literalPhrases T).length = T.length := by
  simp [literalPhrases]

/-- Helper: `T.drop dst` mapped to `MacroPhrase.lit` forms a valid BMS suffix from `dst` under
constant depth `0`. -/
private theorem validBMSAt_drop_literalPhrases {α : Type*} (T : List α) :
    ∀ (k dst : ℕ), dst + k = T.length →
      ValidBMSAt T (fun _ => 0) dst ((T.drop dst).map MacroPhrase.lit)
  | 0, dst, h => by
      have hd : dst = T.length := by omega
      subst hd
      simp [ValidBMSAt]
  | k + 1, dst, h => by
      have hlt : dst < T.length := by omega
      rw [List.drop_eq_getElem_cons hlt, List.map_cons]
      refine ⟨List.getElem?_eq_getElem hlt, ?_⟩
      exact validBMSAt_drop_literalPhrases T k (dst + 1) (by omega)

/-- Every string `T` admits a valid acyclic BMS of size `T.length` (`literalPhrases T`). -/
theorem validBMS_literalPhrases {α : Type*} (T : List α) :
    ValidBMS T (literalPhrases T) :=
  ⟨fun _ => 0, by simpa [literalPhrases] using validBMSAt_drop_literalPhrases T T.length 0 (by omega)⟩

/-- Existence of a valid acyclic BMS of bounded size for any string `T`. -/
theorem exists_validBMS {α : Type*} (T : List α) :
    ∃ k : ℕ, ∃ ps : List (MacroPhrase α), ValidBMS T ps ∧ ps.length ≤ k :=
  ⟨T.length, literalPhrases T, validBMS_literalPhrases T, by simp⟩

/-- Minimum acyclic Bidirectional Macro Scheme size `b(T)` (Storer & Szymanski 1982;
Kempa & Prezza 2018). -/
noncomputable def bmsSize {α : Type*} (T : List α) : ℕ :=
  letI := Classical.decPred (fun k : ℕ => ∃ ps : List (MacroPhrase α), ValidBMS T ps ∧ ps.length ≤ k)
  Nat.find (exists_validBMS T)

/-- Upper-bound introduction rule for `bmsSize T`: any valid acyclic BMS `ps` for `T` satisfies
`bmsSize T ≤ ps.length`. -/
theorem bmsSize_le_of_validBMS {α : Type*} {T : List α} {ps : List (MacroPhrase α)}
    (h : ValidBMS T ps) :
    bmsSize T ≤ ps.length := by
  classical
  unfold bmsSize
  exact Nat.find_min' (exists_validBMS T) ⟨ps, h, le_rfl⟩

/-- Attainment of `bmsSize T`: there exists a valid acyclic BMS `ps` for `T` of exact length
`ps.length = bmsSize T`. -/
theorem exists_validBMS_length_eq_bmsSize {α : Type*} (T : List α) :
    ∃ ps : List (MacroPhrase α), ValidBMS T ps ∧ ps.length = bmsSize T := by
  classical
  have hspec : ∃ ps : List (MacroPhrase α), ValidBMS T ps ∧ ps.length ≤ bmsSize T := by
    unfold bmsSize
    exact Nat.find_spec (exists_validBMS T)
  rcases hspec with ⟨ps, hvalid, hle⟩
  exact ⟨ps, hvalid, le_antisymm hle (bmsSize_le_of_validBMS hvalid)⟩

/-- `bmsSize T ≤ T.length` for every string `T`. -/
theorem bmsSize_le_length {α : Type*} (T : List α) : bmsSize T ≤ T.length := by
  simpa using bmsSize_le_of_validBMS (validBMS_literalPhrases T)

/-- `bmsSize [] = 0`. -/
@[simp]
theorem bmsSize_nil (α : Type*) : bmsSize ([] : List α) = 0 :=
  Nat.eq_zero_of_le_zero (bmsSize_le_length [])

/-- List of destination start offsets of all phrases in `ps` starting from `dst`. -/
def phraseStarts {α : Type*} : ℕ → List (MacroPhrase α) → List ℕ
  | _, [] => []
  | dst, p :: rest => dst :: phraseStarts (dst + p.len) rest

/-- Exact length of `phraseStarts dst ps`. -/
@[simp]
theorem length_phraseStarts {α : Type*} (dst : ℕ) (ps : List (MacroPhrase α)) :
    (phraseStarts dst ps).length = ps.length := by
  induction ps generalizing dst with
  | nil => rfl
  | cons p rest ih => simp [phraseStarts, ih]

/-- Every offset recorded in `phraseStarts dst ps` for a valid BMS suffix satisfies `x < T.length`
and `dst ≤ x`. -/
private theorem mem_phraseStarts_bounds {α : Type*} {T : List α} {depth : ℕ → ℕ} :
    ∀ {dst : ℕ} {ps : List (MacroPhrase α)}, ValidBMSAt T depth dst ps →
      ∀ x ∈ phraseStarts dst ps, dst ≤ x ∧ x < T.length
  | _, [], _, x, hx => by simp [phraseStarts] at hx
  | dst, .lit ch :: rest, ⟨hch, hrest⟩, x, hx => by
      have hlt : dst < T.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hch
        cases hch
      simp only [phraseStarts, MacroPhrase.len, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ⟨le_rfl, hlt⟩
      · rcases mem_phraseStarts_bounds hrest x hmem with ⟨h1, h2⟩
        exact ⟨by omega, h2⟩
  | dst, .copy src len :: rest, ⟨hlen1, hdst, _, _, hrest⟩, x, hx => by
      simp only [phraseStarts, MacroPhrase.len, List.mem_cons] at hx
      rcases hx with rfl | hmem
      · exact ⟨le_rfl, by omega⟩
      · rcases mem_phraseStarts_bounds hrest x hmem with ⟨h1, h2⟩
        exact ⟨by omega, h2⟩

/-- Partition lookup for a valid BMS suffix: for every position `i` with `dst ≤ i < T.length`,
either `i` itself belongs to `phraseStarts dst ps`, or `i` lies strictly inside some copy phrase
`(s, src, len)` with `s < i < s + len`, `s + len ≤ T.length`, and whenever `s + len < T.length`
the boundary `s + len` belongs to `phraseStarts dst ps`. -/
private theorem validBMSAt_locate {α : Type*} {T : List α} {depth : ℕ → ℕ} :
    ∀ {dst : ℕ} {ps : List (MacroPhrase α)}, ValidBMSAt T depth dst ps →
      ∀ {i : ℕ}, dst ≤ i → i < T.length →
        i ∈ phraseStarts dst ps ∨
        ∃ s src len, s < i ∧ i < s + len ∧
          dst ≤ s ∧ s + len ≤ T.length ∧ src + len ≤ T.length ∧
          (s + len < T.length → s + len ∈ phraseStarts dst ps) ∧
          (∀ t < len, T[s + t]? = T[src + t]? ∧ depth (src + t) < depth (s + t))
  | _, [], h, _, hdi, hiT => by
      simp [ValidBMSAt] at h; omega
  | dst, .lit _ :: rest, ⟨_, hrest⟩, i, hdi, hiT => by
      by_cases heq : i = dst
      · subst heq
        exact Or.inl (by simp [phraseStarts])
      · rcases validBMSAt_locate hrest (by omega : dst + 1 ≤ i) hiT with hmem | hcopy
        · exact Or.inl (by simp [phraseStarts, MacroPhrase.len, hmem])
        · rcases hcopy with ⟨s, src, len, hsi, hisl, hd1, hslT, hsrcT, hnext, hmatch⟩
          refine Or.inr ⟨s, src, len, hsi, hisl, by omega, hslT, hsrcT, fun hlt => ?_, hmatch⟩
          simp [phraseStarts, MacroPhrase.len, hnext hlt]
  | dst, .copy src len :: rest, ⟨_, hdst, hsrc, hmatch, hrest⟩, i, hdi, hiT => by
      by_cases heq : i = dst
      · subst heq
        exact Or.inl (by simp [phraseStarts])
      · by_cases hin : i < dst + len
        · refine Or.inr ⟨dst, src, len, by omega, hin, le_rfl, hdst, hsrc, ?_, hmatch⟩
          intro hlt
          cases rest with
          | nil =>
            simp [ValidBMSAt] at hrest; omega
          | cons p' rest' =>
            simp [phraseStarts, MacroPhrase.len]
        · rcases validBMSAt_locate hrest (by omega : dst + len ≤ i) hiT with hmem | hcopy
          · exact Or.inl (by simp [phraseStarts, MacroPhrase.len, hmem])
          · rcases hcopy with ⟨s, src', len', hsi, hisl, hd1, hslT, hsrcT, hnext, hmatch'⟩
            refine Or.inr ⟨s, src', len', hsi, hisl, by omega, hslT, hsrcT, fun hlt => ?_, hmatch'⟩
            simp [phraseStarts, MacroPhrase.len, hnext hlt]

/-- **Phrase-Start Attractor Theorem (`isStringAttractor_phraseStarts`):**
For any valid acyclic Bidirectional Macro Scheme `ps` on `T`, the finset `(phraseStarts 0 ps).toFinset`
of phrase start positions is a valid `0`-based string attractor of `T` (Kempa & Prezza 2018,
Theorem 3.3). -/
theorem isStringAttractor_phraseStarts {α : Type*} [DecidableEq α]
    {T : List α} {depth : ℕ → ℕ} {ps : List (MacroPhrase α)}
    (hvalid : ValidBMSAt T depth 0 ps) :
    IsStringAttractor T (phraseStarts 0 ps).toFinset := by
  let Γ := (phraseStarts 0 ps).toFinset
  refine ⟨fun x hx => (mem_phraseStarts_bounds hvalid x (List.mem_toFinset.mp hx)).2, ?_⟩
  suffices hstrong : ∀ D i j, depth i ≤ D → i ≤ j → j < T.length →
      ∃ i' j', i' ≤ j' ∧ j' < T.length ∧
        substringInclusive T i' j' = substringInclusive T i j ∧
        ∃ x ∈ Γ, i' ≤ x ∧ x ≤ j' by
    intro i j hij hj
    exact hstrong (depth i) i j le_rfl hij hj
  intro D
  induction D with
  | zero =>
    intro i j hD hij hj
    have hiT : i < T.length := Nat.lt_of_le_of_lt hij hj
    rcases validBMSAt_locate hvalid (Nat.zero_le i) hiT with hmem | hcopy
    · exact ⟨i, j, hij, hj, rfl, i, List.mem_toFinset.mpr hmem, le_rfl, hij⟩
    · rcases hcopy with ⟨s, src, len, hsi, hisl, _, _, _, hnext, hmatch⟩
      by_cases hcross : s + len ≤ j
      · have hsl_lt : s + len < T.length := Nat.lt_of_le_of_lt hcross hj
        exact ⟨i, j, hij, hj, rfl, s + len, List.mem_toFinset.mpr (hnext hsl_lt),
          by omega, hcross⟩
      · have hdep := (hmatch (i - s) (by omega)).2
        have hsum : s + (i - s) = i := by omega
        rw [hsum] at hdep
        omega
  | succ D ih =>
    intro i j hD hij hj
    have hiT : i < T.length := Nat.lt_of_le_of_lt hij hj
    rcases validBMSAt_locate hvalid (Nat.zero_le i) hiT with hmem | hcopy
    · exact ⟨i, j, hij, hj, rfl, i, List.mem_toFinset.mpr hmem, le_rfl, hij⟩
    · rcases hcopy with ⟨s, src, len, hsi, hisl, _, _, hsrcT, hnext, hmatch⟩
      by_cases hcross : s + len ≤ j
      · have hsl_lt : s + len < T.length := Nat.lt_of_le_of_lt hcross hj
        exact ⟨i, j, hij, hj, rfl, s + len, List.mem_toFinset.mpr (hnext hsl_lt),
          by omega, hcross⟩
      · let i₁ := src + (i - s)
        let j₁ := src + (j - s)
        have hij₁ : i₁ ≤ j₁ := by dsimp only [i₁, j₁]; omega
        have hj₁ : j₁ < T.length := by dsimp only [j₁]; omega
        have hdep : depth i₁ ≤ D := by
          have hd_step := (hmatch (i - s) (by omega)).2
          have hsum : s + (i - s) = i := by omega
          rw [hsum] at hd_step
          dsimp only [i₁]
          omega
        have hsub_eq : substringInclusive T i₁ j₁ = substringInclusive T i j := by
          rw [substringInclusive_eq_subslice, substringInclusive_eq_subslice]
          have hlen_eq : j₁ + 1 - i₁ = j + 1 - i := by dsimp only [i₁, j₁]; omega
          rw [hlen_eq]
          apply subslice_eq_of_forall_getElem? (by dsimp only [i₁]; omega) (by omega)
          intro t ht
          have hstep := (hmatch ((i - s) + t) (by omega)).1
          have hs1 : src + ((i - s) + t) = i₁ + t := by dsimp only [i₁]; omega
          have hs2 : s + ((i - s) + t) = i + t := by omega
          rw [← hs1, ← hs2]
          exact hstep.symm
        rcases ih i₁ j₁ hdep hij₁ hj₁ with ⟨i', j', hij', hj', hmatch', hhit⟩
        exact ⟨i', j', hij', hj', hmatch'.trans hsub_eq, hhit⟩

/-- **Kempa–Prezza Universality Bound `γ(T) ≤ b(T)` (`kp18_gamma_le_b`):**
For every string `T : List α`, the minimum string attractor size is bounded above by the minimum
acyclic Bidirectional Macro Scheme size (`minAttractorSize T ≤ bmsSize T`, Kempa & Prezza 2018,
Theorem 3.3). -/
theorem kp18_gamma_le_b {α : Type*} [DecidableEq α] (T : List α) :
    minAttractorSize T ≤ bmsSize T := by
  obtain ⟨ps, ⟨depth, hvalid⟩, hlen⟩ := exists_validBMS_length_eq_bmsSize T
  rw [← hlen]
  calc minAttractorSize T
      ≤ (phraseStarts 0 ps).toFinset.card :=
        minAttractorSize_le_of_isStringAttractor (isStringAttractor_phraseStarts hvalid)
    _ ≤ (phraseStarts 0 ps).length := List.toFinset_card_le _
    _ = ps.length := length_phraseStarts 0 ps

/-! ## Section 2: Self-Overlapping (`z_self`) vs. Non-Self-Overlapping (`z_no`) LZ77 -/

/-- Partial validity of a self-overlapping LZ77 phrase list starting at `dst` and ending at
`endPos`: every copy phrase `(src, len)` requires `src < dst` (`src + len` may exceed `dst`). -/
def ValidLZ77SelfPartial {α : Type*} (T : List α) :
    ℕ → List (MacroPhrase α) → ℕ → Prop
  | dst, [], endPos => dst = endPos
  | dst, .lit ch :: rest, endPos =>
      T[dst]? = some ch ∧ ValidLZ77SelfPartial T (dst + 1) rest endPos
  | dst, .copy src len :: rest, endPos =>
      1 ≤ len ∧ src < dst ∧ dst + len ≤ T.length ∧
      (∀ t < len, T[dst + t]? = T[src + t]?) ∧
      ValidLZ77SelfPartial T (dst + len) rest endPos

/-- Full self-overlapping LZ77 validity on `T` (`dst = 0`, `endPos = T.length`). -/
def ValidLZ77Self {α : Type*} (T : List α) (ps : List (MacroPhrase α)) : Prop :=
  ValidLZ77SelfPartial T 0 ps T.length

/-- Concatenation of valid partial self-overlapping LZ77 parsings. -/
theorem validLZ77SelfPartial_append {α : Type*} {T : List α} :
    ∀ {d₀ d₁ d₂ : ℕ} {ps₁ ps₂ : List (MacroPhrase α)},
      ValidLZ77SelfPartial T d₀ ps₁ d₁ →
      ValidLZ77SelfPartial T d₁ ps₂ d₂ →
      ValidLZ77SelfPartial T d₀ (ps₁ ++ ps₂) d₂
  | _, _, _, [], _, h1, h2 => by
      simp only [ValidLZ77SelfPartial] at h1
      subst h1; exact h2
  | _, _, _, .lit _ :: _, _, ⟨hch, hrest⟩, h2 =>
      ⟨hch, validLZ77SelfPartial_append hrest h2⟩
  | _, _, _, .copy _ _ :: _, _, ⟨hl, hs, hd, hm, hrest⟩, h2 =>
      ⟨hl, hs, hd, hm, validLZ77SelfPartial_append hrest h2⟩

/-- Partial validity of a non-self-overlapping LZ77 phrase list starting at `dst` and ending at
`endPos`: every copy phrase `(src, len)` strictly requires `src + len ≤ dst`. -/
def ValidLZ77NoPartial {α : Type*} (T : List α) :
    ℕ → List (MacroPhrase α) → ℕ → Prop
  | dst, [], endPos => dst = endPos
  | dst, .lit ch :: rest, endPos =>
      T[dst]? = some ch ∧ ValidLZ77NoPartial T (dst + 1) rest endPos
  | dst, .copy src len :: rest, endPos =>
      1 ≤ len ∧ src + len ≤ dst ∧ dst + len ≤ T.length ∧
      (∀ t < len, T[dst + t]? = T[src + t]?) ∧
      ValidLZ77NoPartial T (dst + len) rest endPos

/-- Full non-self-overlapping LZ77 validity on `T` (`dst = 0`, `endPos = T.length`). -/
def ValidLZ77No {α : Type*} (T : List α) (ps : List (MacroPhrase α)) : Prop :=
  ValidLZ77NoPartial T 0 ps T.length

/-- Helper: `T.drop dst` mapped to `MacroPhrase.lit` is a valid non-self-overlapping LZ77 suffix. -/
private theorem validLZ77NoPartial_drop_literalPhrases {α : Type*} (T : List α) :
    ∀ (k dst : ℕ), dst + k = T.length →
      ValidLZ77NoPartial T dst ((T.drop dst).map MacroPhrase.lit) T.length
  | 0, dst, h => by
      have hd : dst = T.length := by omega
      subst hd; simp [ValidLZ77NoPartial]
  | k + 1, dst, h => by
      have hlt : dst < T.length := by omega
      rw [List.drop_eq_getElem_cons hlt, List.map_cons]
      exact ⟨List.getElem?_eq_getElem hlt,
        validLZ77NoPartial_drop_literalPhrases T k (dst + 1) (by omega)⟩

/-- `literalPhrases T` is a valid non-self-overlapping LZ77 parsing of `T`. -/
theorem validLZ77No_literalPhrases {α : Type*} (T : List α) :
    ValidLZ77No T (literalPhrases T) := by
  simpa [ValidLZ77No, literalPhrases] using
    validLZ77NoPartial_drop_literalPhrases T T.length 0 (by omega)

/-- Every valid non-self-overlapping LZ77 partial parsing is a valid self-overlapping LZ77 partial
parsing (`src + len ≤ dst` and `1 ≤ len` imply `src < dst`). -/
theorem validLZ77NoPartial_imp_self {α : Type*} {T : List α} :
    ∀ {dst endPos : ℕ} {ps : List (MacroPhrase α)},
      ValidLZ77NoPartial T dst ps endPos → ValidLZ77SelfPartial T dst ps endPos
  | _, _, [], h => h
  | _, _, .lit _ :: _, ⟨hch, hrest⟩ => ⟨hch, validLZ77NoPartial_imp_self hrest⟩
  | _, _, .copy _ _ :: _, ⟨hl, hno, hd, hm, hrest⟩ =>
      ⟨hl, by omega, hd, hm, validLZ77NoPartial_imp_self hrest⟩

/-- Every valid self-overlapping LZ77 parsing is a valid acyclic BMS under identity depth
`depth i = i` (`src < dst` implies `src + t < dst + t`). -/
theorem validLZ77Self_imp_validBMS {α : Type*} {T : List α} {ps : List (MacroPhrase α)}
    (h : ValidLZ77Self T ps) :
    ValidBMS T ps := by
  refine ⟨fun i => i, ?_⟩
  have haux : ∀ {dst : ℕ} {qs : List (MacroPhrase α)},
      ValidLZ77SelfPartial T dst qs T.length → ValidBMSAt T (fun i => i) dst qs := by
    intro dst qs hq
    induction qs generalizing dst with
    | nil => exact hq
    | cons p rest ih =>
      cases p with
      | lit ch =>
        exact ⟨hq.1, ih hq.2⟩
      | copy src len =>
        rcases hq with ⟨hl, hlt, hd, hm, hrest⟩
        refine ⟨hl, hd, by omega, fun t ht => ⟨hm t ht, by dsimp; omega⟩, ih hrest⟩
  exact haux h

/-- Existence of a valid self-overlapping LZ77 parsing for any string `T`. -/
theorem exists_validLZ77Self {α : Type*} (T : List α) :
    ∃ k : ℕ, ∃ ps : List (MacroPhrase α), ValidLZ77Self T ps ∧ ps.length ≤ k :=
  ⟨T.length, literalPhrases T, validLZ77NoPartial_imp_self (validLZ77No_literalPhrases T), by simp⟩

/-- Existence of a valid non-self-overlapping LZ77 parsing for any string `T`. -/
theorem exists_validLZ77No {α : Type*} (T : List α) :
    ∃ k : ℕ, ∃ ps : List (MacroPhrase α), ValidLZ77No T ps ∧ ps.length ≤ k :=
  ⟨T.length, literalPhrases T, validLZ77No_literalPhrases T, by simp⟩

/-- Minimum self-overlapping LZ77 phrase count `z_self(T)` (pinned as `z(T) := z_self(T)` across
Navarro 2021 and Kempa & Prezza 2018). -/
noncomputable def lz77SelfSize {α : Type*} (T : List α) : ℕ :=
  letI := Classical.decPred
    (fun k : ℕ => ∃ ps : List (MacroPhrase α), ValidLZ77Self T ps ∧ ps.length ≤ k)
  Nat.find (exists_validLZ77Self T)

/-- Minimum non-self-overlapping LZ77 phrase count `z_no(T)`. -/
noncomputable def lz77NoSize {α : Type*} (T : List α) : ℕ :=
  letI := Classical.decPred
    (fun k : ℕ => ∃ ps : List (MacroPhrase α), ValidLZ77No T ps ∧ ps.length ≤ k)
  Nat.find (exists_validLZ77No T)

/-- Upper-bound rule for `lz77SelfSize T`. -/
theorem lz77SelfSize_le_of_valid {α : Type*} {T : List α} {ps : List (MacroPhrase α)}
    (h : ValidLZ77Self T ps) :
    lz77SelfSize T ≤ ps.length := by
  classical
  unfold lz77SelfSize
  exact Nat.find_min' (exists_validLZ77Self T) ⟨ps, h, le_rfl⟩

/-- Attainment of `lz77SelfSize T`. -/
theorem exists_validLZ77Self_length_eq {α : Type*} (T : List α) :
    ∃ ps : List (MacroPhrase α), ValidLZ77Self T ps ∧ ps.length = lz77SelfSize T := by
  classical
  have hspec : ∃ ps : List (MacroPhrase α), ValidLZ77Self T ps ∧ ps.length ≤ lz77SelfSize T := by
    unfold lz77SelfSize
    exact Nat.find_spec (exists_validLZ77Self T)
  rcases hspec with ⟨ps, hv, hle⟩
  exact ⟨ps, hv, le_antisymm hle (lz77SelfSize_le_of_valid hv)⟩

/-- Upper-bound rule for `lz77NoSize T`. -/
theorem lz77NoSize_le_of_valid {α : Type*} {T : List α} {ps : List (MacroPhrase α)}
    (h : ValidLZ77No T ps) :
    lz77NoSize T ≤ ps.length := by
  classical
  unfold lz77NoSize
  exact Nat.find_min' (exists_validLZ77No T) ⟨ps, h, le_rfl⟩

/-- Attainment of `lz77NoSize T`. -/
theorem exists_validLZ77No_length_eq {α : Type*} (T : List α) :
    ∃ ps : List (MacroPhrase α), ValidLZ77No T ps ∧ ps.length = lz77NoSize T := by
  classical
  have hspec : ∃ ps : List (MacroPhrase α), ValidLZ77No T ps ∧ ps.length ≤ lz77NoSize T := by
    unfold lz77NoSize
    exact Nat.find_spec (exists_validLZ77No T)
  rcases hspec with ⟨ps, hv, hle⟩
  exact ⟨ps, hv, le_antisymm hle (lz77NoSize_le_of_valid hv)⟩

/-- Universal inequality `b(T) ≤ z_self(T)`: every self-overlapping LZ77 parsing is an acyclic
Bidirectional Macro Scheme. -/
theorem bms_le_lz77Self {α : Type*} (T : List α) :
    bmsSize T ≤ lz77SelfSize T := by
  obtain ⟨ps, hv, hlen⟩ := exists_validLZ77Self_length_eq T
  rw [← hlen]
  exact bmsSize_le_of_validBMS (validLZ77Self_imp_validBMS hv)

/-- Universal inequality `z_self(T) ≤ z_no(T)`: every non-self-overlapping LZ77 parsing is a valid
self-overlapping LZ77 parsing. -/
theorem lz77Self_le_lz77No {α : Type*} (T : List α) :
    lz77SelfSize T ≤ lz77NoSize T := by
  obtain ⟨ps, hv, hlen⟩ := exists_validLZ77No_length_eq T
  rw [← hlen]
  exact lz77SelfSize_le_of_valid (validLZ77NoPartial_imp_self hv)

/-! ## Section 3: `RLSLP` (`g_rl`), `SLP` (`g`), and Complete Hierarchy `δ ≤ γ ≤ b ≤ z_self ≤ g_rl ≤ g` -/

/-- A production rule in a Run-Length Straight-Line Program (Nishimoto et al.; Navarro 2021,
Section 3.5):
- `term ch`: terminal rule `X_i → ch` of RHS cost `1`,
- `seq a b rest`: multi-ary concatenation `X_i → X_a X_b …` (`≥ 2` earlier nonterminals) of RHS
  cost `2 + rest.length`,
- `pow base exp`: run-length power `X_i → X_{base}^{exp}` (`exp ≥ 2`) of Navarro sum-of-RHS-lengths
  cost `|A → B^k| = 2`. -/
inductive RLSLPRule (α : Type*) where
  | term (ch : α) : RLSLPRule α
  | seq (first second : ℕ) (rest : List ℕ) : RLSLPRule α
  | pow (base exp : ℕ) : RLSLPRule α
  deriving DecidableEq, Repr

/-- Navarro '21 sum-of-RHS-lengths cost of a single `RLSLPRule` (`|A → B^k| = 2`). -/
def RLSLPRule.cost {α : Type*} : RLSLPRule α → ℕ
  | .term _ => 1
  | .seq _ _ rest => 2 + rest.length
  | .pow _ _ => 2

/-- Every `RLSLPRule` has cost at least `1`. -/
theorem RLSLPRule.one_le_cost {α : Type*} (r : RLSLPRule α) : 1 ≤ r.cost := by
  cases r <;> (simp [RLSLPRule.cost]; try omega)

/-- Predicate identifying plain Straight-Line Program (`SLP`) rules (no `pow` rules). -/
def RLSLPRule.isPlainSLP {α : Type*} : RLSLPRule α → Bool
  | .pow _ _ => false
  | _ => true

/-- DAG well-formedness of rule `r` at nonterminal index `idx` (`∀ child < idx`, and `2 ≤ exp` on
`pow`). -/
def RLSLPRule.WellFormedAt {α : Type*} (idx : ℕ) : RLSLPRule α → Prop
  | .term _ => True
  | .seq a b rest => ∀ j ∈ a :: b :: rest, j < idx
  | .pow base exp => base < idx ∧ 2 ≤ exp

/-- Single-rule string expansion given the table `vals` of already-evaluated nonterminals `0 .. idx-1`. -/
def evalSingleRLSLPRule {α : Type*} (vals : List (List α)) : RLSLPRule α → List α
  | .term ch => [ch]
  | .seq a b rest => (a :: b :: rest).flatMap (fun j => vals[j]?.getD [])
  | .pow base exp => (List.replicate exp (vals[base]?.getD [])).flatten

/-- Bottom-up evaluation table `vals` (`vals.length = rules.length`) of an `RLSLP` rule list. -/
def evalRLSLPRules {α : Type*} (rules : List (RLSLPRule α)) : List (List α) :=
  rules.foldl (fun vals r => vals ++ [evalSingleRLSLPRule vals r]) []

/-- Step lemma for `evalRLSLPRules (rules ++ [r])`. -/
theorem evalRLSLPRules_snoc {α : Type*} (rules : List (RLSLPRule α)) (r : RLSLPRule α) :
    evalRLSLPRules (rules ++ [r]) =
      evalRLSLPRules rules ++ [evalSingleRLSLPRule (evalRLSLPRules rules) r] := by
  simp [evalRLSLPRules]

/-- `(evalRLSLPRules rules).length = rules.length`. -/
@[simp]
theorem length_evalRLSLPRules {α : Type*} (rules : List (RLSLPRule α)) :
    (evalRLSLPRules rules).length = rules.length := by
  induction rules using List.reverseRecOn with
  | nil => rfl
  | append_singleton rs r ih =>
    rw [evalRLSLPRules_snoc]
    simp [ih]

/-- Prefix stability of `evalRLSLPRules`: extending a rule list appends new entries without changing
earlier expansions. -/
theorem evalRLSLPRules_prefix {α : Type*} (rs₁ rs₂ : List (RLSLPRule α)) :
    evalRLSLPRules rs₁ <+: evalRLSLPRules (rs₁ ++ rs₂) := by
  induction rs₂ using List.reverseRecOn with
  | nil => simp
  | append_singleton mid r ih =>
    rw [← List.append_assoc, evalRLSLPRules_snoc]
    exact ih.trans (List.prefix_append _ _)

/-- Exact lookup equation `(evalRLSLPRules rules)[i]?` in terms of rule `rules[i]?` and prefix
expansions. -/
theorem getElem?_evalRLSLPRules {α : Type*} (rules : List (RLSLPRule α)) {i : ℕ}
    (hi : i < rules.length) :
    (evalRLSLPRules rules)[i]? =
      some (evalSingleRLSLPRule (evalRLSLPRules (rules.take i)) rules[i]) := by
  have hsplit : rules = (rules.take i ++ [rules[i]]) ++ rules.drop (i + 1) := by
    rw [List.take_concat_get' rules i hi, List.take_append_drop]
  have hpre := evalRLSLPRules_prefix (rules.take i ++ [rules[i]]) (rules.drop (i + 1))
  rw [← hsplit] at hpre
  rcases hpre with ⟨tail, htail⟩
  rw [← htail, evalRLSLPRules_snoc, List.append_assoc]
  have hlen_take : (evalRLSLPRules (rules.take i)).length = i := by
    simp [Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [List.getElem?_append_right (by omega), hlen_take, Nat.sub_self]
  rfl

/-- Total Navarro '21 RHS-sum cost of an `RLSLP` rule list. -/
def rlslpTotalCost {α : Type*} (rules : List (RLSLPRule α)) : ℕ :=
  (rules.map RLSLPRule.cost).sum

/-- Full validity of an `RLSLP` rule list generating `T`: either `rules = []` and `T = []`, or
`rules ≠ []`, every rule `i < rules.length` satisfies `WellFormedAt i`, and the last nonterminal
expands to `T`. -/
def ValidRLSLP {α : Type*} (T : List α) (rules : List (RLSLPRule α)) : Prop :=
  (rules = [] ∧ T = []) ∨
    (rules ≠ [] ∧
      (∀ (i : ℕ) (hi : i < rules.length), rules[i].WellFormedAt i) ∧
      (evalRLSLPRules rules)[rules.length - 1]? = some T)

/-- Full validity of a plain `SLP` (an `RLSLP` with no `pow` rules) generating `T`. -/
def ValidSLP {α : Type*} (T : List α) (rules : List (RLSLPRule α)) : Prop :=
  ValidRLSLP T rules ∧ ∀ r ∈ rules, r.isPlainSLP = true

/-- Every nonterminal in a well-formed `RLSLP` expands to a nonempty string (`1 ≤ |val_i|`). -/
theorem evalRLSLPRules_pos_length {α : Type*} {rules : List (RLSLPRule α)}
    (hwf : ∀ (i : ℕ) (hi : i < rules.length), rules[i].WellFormedAt i) :
    ∀ (i : ℕ), i < rules.length → 1 ≤ ((evalRLSLPRules rules)[i]?.getD []).length := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rw [getElem?_evalRLSLPRules rules hi]
    dsimp only [Option.getD]
    have hwfi := hwf i hi
    have hpre_eq : ∀ j < i,
        (evalRLSLPRules (rules.take i))[j]? = (evalRLSLPRules rules)[j]? := by
      intro j hj
      have hp := evalRLSLPRules_prefix (rules.take i) (rules.drop i)
      rw [List.take_append_drop] at hp
      rcases hp with ⟨tail, htail⟩
      rw [← htail, List.getElem?_append_left]
      simp [Nat.min_eq_left (Nat.le_of_lt hi), hj]
    cases hr : rules[i] with
    | term ch =>
      simp [evalSingleRLSLPRule]
    | seq a b rest =>
      rw [hr] at hwfi
      have ha_lt : a < i := hwfi a (List.mem_cons_self ..)
      have ha_pos := ih a ha_lt (Nat.lt_trans ha_lt hi)
      simp only [evalSingleRLSLPRule, List.flatMap_cons, List.length_append]
      rw [hpre_eq a ha_lt]
      omega
    | pow base exp =>
      rw [hr] at hwfi
      rcases hwfi with ⟨hb_lt, hexp⟩
      have hb_pos := ih base hb_lt (Nat.lt_trans hb_lt hi)
      simp only [evalSingleRLSLPRule, List.length_flatten, List.map_replicate, List.sum_replicate]
      rw [hpre_eq base hb_lt]
      exact Nat.mul_pos (by omega) hb_pos

/-- Every string `T` admits a valid plain `SLP` (and therefore a valid `RLSLP`). -/
theorem exists_validSLP {α : Type*} (T : List α) :
    ∃ k : ℕ, ∃ rules : List (RLSLPRule α), ValidSLP T rules ∧ rlslpTotalCost rules ≤ k := by
  induction T using List.reverseRecOn with
  | nil =>
    exact ⟨0, [], ⟨Or.inl ⟨rfl, rfl⟩, by simp⟩, by simp [rlslpTotalCost]⟩
  | append_singleton pre ch ih =>
    by_cases hpre : pre = []
    · subst hpre
      refine ⟨1, [.term ch], ⟨Or.inr ⟨by simp, ?_, ?_⟩, ?_⟩, by simp [rlslpTotalCost, RLSLPRule.cost]⟩
      · intro i hi
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; trivial
      · simp [evalRLSLPRules, evalSingleRLSLPRule]
      · simp [RLSLPRule.isPlainSLP]
    · rcases ih with ⟨_, rs, ⟨hv, hplain⟩, _⟩
      rcases hv with ⟨rfl, hnil⟩ | ⟨hrne, hwf, heval⟩
      · exact False.elim (hpre hnil)
      · let rs' := rs ++ [.term ch, .seq (rs.length - 1) rs.length []]
        refine ⟨rlslpTotalCost rs', rs', ⟨Or.inr ⟨by simp [rs'], ?_, ?_⟩, ?_⟩, le_rfl⟩
        · intro i hi
          have hlen_pos : 1 ≤ rs.length := List.length_pos_iff.mpr hrne
          have hlen' : rs'.length = rs.length + 2 := by simp [rs']
          by_cases h1 : i < rs.length
          · have hget : rs'[i] = rs[i] := List.getElem_append_left h1
            rw [hget]
            exact hwf i h1
          · by_cases h2 : i = rs.length
            · subst h2
              have hget : rs'[rs.length] = RLSLPRule.term ch := by
                simp [rs']
              rw [hget]; trivial
            · have hi_eq : i = rs.length + 1 := by omega
              subst hi_eq
              have hget : rs'[rs.length + 1] = RLSLPRule.seq (rs.length - 1) rs.length [] := by
                dsimp only [rs']
                rw [List.getElem_append_right (by omega)]
                have hsub : rs.length + 1 - rs.length = 1 := by omega
                simp [hsub]
              rw [hget]
              intro j hj
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
              rcases hj with rfl | rfl <;> omega
        · have hlen_pos : 1 ≤ rs.length := List.length_pos_iff.mpr hrne
          dsimp only [rs']
          have hsplit : rs ++ [RLSLPRule.term ch, RLSLPRule.seq (rs.length - 1) rs.length []] =
              (rs ++ [RLSLPRule.term ch]) ++ [RLSLPRule.seq (rs.length - 1) rs.length []] := by
            simp
          rw [hsplit, evalRLSLPRules_snoc, evalRLSLPRules_snoc]
          have hidx : ((rs ++ [RLSLPRule.term ch]) ++
              [RLSLPRule.seq (rs.length - 1) rs.length []]).length - 1 = rs.length + 1 := by
            simp
          rw [hidx]
          have hlen_mid : (evalRLSLPRules rs ++
              [evalSingleRLSLPRule (evalRLSLPRules rs) (RLSLPRule.term ch)]).length =
              rs.length + 1 := by simp
          rw [List.getElem?_append_right (by rw [hlen_mid]), hlen_mid, Nat.sub_self]
          simp only [List.getElem?_cons_zero, Option.some.injEq, evalSingleRLSLPRule,
            List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hleft : (evalRLSLPRules rs ++ [[ch]])[rs.length - 1]? = some pre := by
            rw [List.getElem?_append_left (by simp; omega)]
            exact heval
          have hright : (evalRLSLPRules rs ++ [[ch]])[rs.length]? = some [ch] := by
            rw [List.getElem?_append_right (by simp), length_evalRLSLPRules, Nat.sub_self]
            rfl
          rw [hleft, hright]
          rfl
        · intro r hr
          simp only [rs', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with hmem | rfl | rfl
          · exact hplain r hmem
          · rfl
          · rfl

/-- Existence of a valid `RLSLP` for any string `T`. -/
theorem exists_validRLSLP {α : Type*} (T : List α) :
    ∃ k : ℕ, ∃ rules : List (RLSLPRule α), ValidRLSLP T rules ∧ rlslpTotalCost rules ≤ k := by
  rcases exists_validSLP T with ⟨k, rs, ⟨hv, _⟩, hle⟩
  exact ⟨k, rs, hv, hle⟩

/-- Minimum Run-Length Straight-Line Program size `g_rl(T)` under Navarro's sum-of-RHS-lengths
measure (`|A → B^k| = 2`). -/
noncomputable def rlslpSize {α : Type*} (T : List α) : ℕ :=
  letI := Classical.decPred
    (fun k : ℕ => ∃ rs : List (RLSLPRule α), ValidRLSLP T rs ∧ rlslpTotalCost rs ≤ k)
  Nat.find (exists_validRLSLP T)

/-- Minimum plain Straight-Line Program size `g(T)` under Navarro's sum-of-RHS-lengths measure. -/
noncomputable def slpSize {α : Type*} (T : List α) : ℕ :=
  letI := Classical.decPred
    (fun k : ℕ => ∃ rs : List (RLSLPRule α), ValidSLP T rs ∧ rlslpTotalCost rs ≤ k)
  Nat.find (exists_validSLP T)

/-- Upper-bound rule for `rlslpSize T`. -/
theorem rlslpSize_le_of_valid {α : Type*} {T : List α} {rs : List (RLSLPRule α)}
    (h : ValidRLSLP T rs) :
    rlslpSize T ≤ rlslpTotalCost rs := by
  classical
  unfold rlslpSize
  exact Nat.find_min' (exists_validRLSLP T) ⟨rs, h, le_rfl⟩

/-- Attainment of `rlslpSize T`. -/
theorem exists_validRLSLP_cost_eq {α : Type*} (T : List α) :
    ∃ rs : List (RLSLPRule α), ValidRLSLP T rs ∧ rlslpTotalCost rs = rlslpSize T := by
  classical
  have hspec : ∃ rs : List (RLSLPRule α), ValidRLSLP T rs ∧ rlslpTotalCost rs ≤ rlslpSize T := by
    unfold rlslpSize
    exact Nat.find_spec (exists_validRLSLP T)
  rcases hspec with ⟨rs, hv, hle⟩
  exact ⟨rs, hv, le_antisymm hle (rlslpSize_le_of_valid hv)⟩

/-- Upper-bound rule for `slpSize T`. -/
theorem slpSize_le_of_valid {α : Type*} {T : List α} {rs : List (RLSLPRule α)}
    (h : ValidSLP T rs) :
    slpSize T ≤ rlslpTotalCost rs := by
  classical
  unfold slpSize
  exact Nat.find_min' (exists_validSLP T) ⟨rs, h, le_rfl⟩

/-- Attainment of `slpSize T`. -/
theorem exists_validSLP_cost_eq {α : Type*} (T : List α) :
    ∃ rs : List (RLSLPRule α), ValidSLP T rs ∧ rlslpTotalCost rs = slpSize T := by
  classical
  have hspec : ∃ rs : List (RLSLPRule α), ValidSLP T rs ∧ rlslpTotalCost rs ≤ slpSize T := by
    unfold slpSize
    exact Nat.find_spec (exists_validSLP T)
  rcases hspec with ⟨rs, hv, hle⟩
  exact ⟨rs, hv, le_antisymm hle (slpSize_le_of_valid hv)⟩

/-- Universal inequality `g_rl(T) ≤ g(T)`: every plain `SLP` is a valid `RLSLP` of identical cost. -/
theorem rlslp_le_slp {α : Type*} (T : List α) :
    rlslpSize T ≤ slpSize T := by
  obtain ⟨rs, ⟨hv, _⟩, hcost⟩ := exists_validSLP_cost_eq T
  rw [← hcost]
  exact rlslpSize_le_of_valid hv

/-- State for the left-to-right first-occurrence `RLSLP → LZ77Self` compiler. -/
private structure EmitState (α : Type*) where
  phrases : List (MacroPhrase α)
  pos : ℕ
  seen : Finset ℕ
  firstPos : ℕ → ℕ

/-- Potential function `Φ(seen) = ∑_{u ∈ seen} (cost(R_u) - 1)` charging repeated nonterminals and
self-overlapping run-length suffixes against expanded `RLSLP` rules. -/
private def rlslpPotential {α : Type*} (rules : List (RLSLPRule α)) (seen : Finset ℕ) : ℕ :=
  seen.sum (fun u => match rules[u]? with | some r => r.cost - 1 | none => 0)

/-- Fuel-indexed left-to-right `RLSLP → LZ77Self` phrase emitter:
- if `u ∈ st.seen`, emits 1 copy phrase from `st.firstPos u`;
- if `u ∉ st.seen`, expands `rules[u]` once at `p₀ = st.pos` (using 1 self-overlapping copy phrase
  `copy p₀ ((exp - 1) * L)` for `pow base exp`) and records `u ∈ seen` with `firstPos u = p₀`. -/
private def compileRLSLPSym {α : Type*} (rules : List (RLSLPRule α)) (vals : List (List α)) :
    ℕ → ℕ → EmitState α → EmitState α
  | 0, _, st => st
  | fuel + 1, u, st =>
      if u ∈ st.seen then
        let L := (vals[u]?.getD []).length
        { st with
          phrases := st.phrases ++ [.copy (st.firstPos u) L]
          pos := st.pos + L }
      else
        let p₀ := st.pos
        let record (st₁ : EmitState α) : EmitState α :=
          { st₁ with
            seen := insert u st₁.seen
            firstPos := fun w => if w = u then p₀ else st₁.firstPos w }
        match rules[u]? with
        | some (.term ch) =>
            record { st with phrases := st.phrases ++ [.lit ch], pos := p₀ + 1 }
        | some (.seq a b rest) =>
            let st₁ := (a :: b :: rest).foldl (fun acc j => compileRLSLPSym rules vals fuel j acc) st
            record st₁
        | some (.pow base exp) =>
            let st₁ := compileRLSLPSym rules vals fuel base st
            let L := (vals[base]?.getD []).length
            let rem := (exp - 1) * L
            record
              { st₁ with
                phrases := st₁.phrases ++ [.copy p₀ rem]
                pos := st₁.pos + rem }
        | none => st

/-- Invariant maintained across `compileRLSLPSym`: every `w ∈ st.seen` is `< rules.length` and has a
completed earlier occurrence `vals[w]` at `st.firstPos w` strictly ending at `≤ st.pos`. -/
private def CompileInv {α : Type*} (T : List α) (rules : List (RLSLPRule α))
    (vals : List (List α)) (st : EmitState α) : Prop :=
  st.pos ≤ T.length ∧
    ∀ w ∈ st.seen, w < rules.length ∧
      st.firstPos w + (vals[w]?.getD []).length ≤ st.pos ∧
      subslice T (st.firstPos w) (vals[w]?.getD []).length = vals[w]?.getD []

/-- Helper: periodicity of `(List.replicate exp W).flatten` (`exp ≥ 2`, `1 ≤ W.length`): for every
offset `t < (exp - 1) * W.length`, index `W.length + t` equals index `t`. -/
private theorem getElem?_replicate_flatten_shift {α : Type*} (W : List α) {exp : ℕ}
    (hexp : 2 ≤ exp) :
    ∀ t < (exp - 1) * W.length,
      ((List.replicate exp W).flatten)[W.length + t]? =
        ((List.replicate exp W).flatten)[t]? := by
  rcases exp with _ | _ | m
  · omega
  · omega
  · induction m with
    | zero =>
      intro t ht
      have ht' : t < W.length := by simpa using ht
      have hrep : (List.replicate 2 W).flatten = W ++ W := by
        simp [List.replicate_succ]
      rw [hrep, List.getElem?_append_right (Nat.le_add_right W.length t),
        Nat.add_sub_cancel_left, List.getElem?_append_left ht']
    | succ m ih =>
      intro t ht
      have hsplit : (List.replicate (m + 3) W).flatten =
          W ++ (List.replicate (m + 2) W).flatten := by
        simp [List.replicate_succ]
      by_cases hfirst : t < W.length
      · have hsplit2 : (List.replicate (m + 2) W).flatten =
            W ++ (List.replicate (m + 1) W).flatten := by
          simp [List.replicate_succ]
        rw [hsplit, List.getElem?_append_right (Nat.le_add_right W.length t),
          Nat.add_sub_cancel_left, List.getElem?_append_left hfirst,
          hsplit2, List.getElem?_append_left hfirst]
      · have ht' : t - W.length < (m + 2 - 1) * W.length := by
          have ht_simp : t < (m + 2) * W.length := by simpa using ht
          have hmul : (m + 2) * W.length = (m + 1) * W.length + W.length := by ring
          change t - W.length < (m + 1) * W.length
          omega
        have hstep := ih (by omega) (t - W.length) ht'
        have hsum : W.length + (t - W.length) = t := by omega
        rw [hsum] at hstep
        rw [hsplit, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left,
          List.getElem?_append_right (by omega : W.length ≤ t), hstep]

/-- Helper: character lookup from `subslice T pos W.length = W`. -/
private theorem getElem?_of_subslice_eq {α : Type*} {T W : List α} {pos t : ℕ}
    (h : subslice T pos W.length = W) (ht : t < W.length) :
    T[pos + t]? = W[t]? := by
  rw [← getElem?_subslice T pos W.length ht, h]

/-- Helper: decomposing `subslice T pos (U ++ V).length = U ++ V` into left and right subslices. -/
private theorem subslice_append_split {α : Type*} {T U V : List α} {pos : ℕ}
    (hbound : pos + (U ++ V).length ≤ T.length)
    (heq : subslice T pos (U ++ V).length = U ++ V) :
    subslice T pos U.length = U ∧ subslice T (pos + U.length) V.length = V := by
  have hbound' : pos + (U.length + V.length) ≤ T.length := by simpa using hbound
  constructor
  · conv_rhs => rw [← subslice_zero_length U]
    apply subslice_eq_of_forall_getElem? (by omega) (Nat.zero_add U.length).le
    intro t ht
    have h := getElem?_of_subslice_eq heq (t := t) (by simp; omega)
    rw [List.getElem?_append_left ht] at h
    rw [Nat.zero_add]
    exact h
  · conv_rhs => rw [← subslice_zero_length V]
    apply subslice_eq_of_forall_getElem? (by omega) (Nat.zero_add V.length).le
    intro t ht
    have h := getElem?_of_subslice_eq heq (t := U.length + t) (by simp; omega)
    rw [← Nat.add_assoc, List.getElem?_append_right (Nat.le_add_right U.length t),
      Nat.add_sub_cancel_left] at h
    rw [Nat.zero_add]
    exact h

/-- Main inductive correctness and potential-telescoping theorem for `compileRLSLPSym`. -/
private theorem compileRLSLPSym_spec {α : Type*} {T : List α} {rules : List (RLSLPRule α)}
    (hwf : ∀ (i : ℕ) (hi : i < rules.length), rules[i].WellFormedAt i) :
    let vals := evalRLSLPRules rules
    ∀ (fuel u : ℕ) (st : EmitState α),
      u < fuel →
      u < rules.length →
      CompileInv T rules vals st →
      st.pos + (vals[u]?.getD []).length ≤ T.length →
      subslice T st.pos (vals[u]?.getD []).length = vals[u]?.getD [] →
      let st' := compileRLSLPSym rules vals fuel u st
      (∃ delta, st'.phrases = st.phrases ++ delta ∧
        ValidLZ77SelfPartial T st.pos delta st'.pos) ∧
      st'.pos = st.pos + (vals[u]?.getD []).length ∧
      st.seen ⊆ st'.seen ∧
      u ∈ st'.seen ∧
      (∀ w ∈ st'.seen, w ∈ st.seen ∨ w ≤ u) ∧
      CompileInv T rules vals st' ∧
      st'.phrases.length + rlslpPotential rules st.seen =
        st.phrases.length + rlslpPotential rules st'.seen + 1 := by
  intro vals fuel
  induction fuel with
  | zero =>
    intro u _ hlt; omega
  | succ fuel ih =>
    intro u st huf hu_lt hinv hpos_le hsub
    have hval_pos : 1 ≤ (vals[u]?.getD []).length := evalRLSLPRules_pos_length hwf u hu_lt
    by_cases hseen : u ∈ st.seen
    · -- Already expanded earlier: emit 1 copy phrase from `st.firstPos u`.
      have hst_eq : compileRLSLPSym rules vals (fuel + 1) u st =
          { st with
            phrases := st.phrases ++ [.copy (st.firstPos u) (vals[u]?.getD []).length]
            pos := st.pos + (vals[u]?.getD []).length } := by
        simp [compileRLSLPSym, hseen]
      rw [hst_eq]
      rcases hinv.2 u hseen with ⟨_, hfp_le, hfp_sub⟩
      refine ⟨⟨[.copy (st.firstPos u) (vals[u]?.getD []).length], rfl, ?_⟩,
        rfl, Finset.Subset.refl _, hseen, fun w hw => Or.inl hw, ?_, ?_⟩
      · refine ⟨hval_pos, by omega, hpos_le, fun t ht => ?_, rfl⟩
        have h1 := getElem?_of_subslice_eq hsub ht
        have h2 := getElem?_of_subslice_eq hfp_sub ht
        exact h1.trans h2.symm
      · refine ⟨hpos_le, fun w hw => ?_⟩
        rcases hinv.2 w hw with ⟨hw1, hw2, hw3⟩
        dsimp only
        exact ⟨hw1, by omega, hw3⟩
      · simp only [List.length_append, List.length_singleton]
        omega
    · -- First expansion of `u`: dispatch on `rules[u]`!
      have hget_r : rules[u]? = some rules[u] := List.getElem?_eq_getElem hu_lt
      have hval_eq : vals[u]?.getD [] = evalSingleRLSLPRule vals rules[u] := by
        dsimp only [vals]
        rw [getElem?_evalRLSLPRules rules hu_lt]
        dsimp only [Option.getD]
        have hpre_eq : ∀ j < u,
            (evalRLSLPRules (rules.take u))[j]? = (evalRLSLPRules rules)[j]? := by
          intro j hj
          have hp := evalRLSLPRules_prefix (rules.take u) (rules.drop u)
          rw [List.take_append_drop] at hp
          rcases hp with ⟨tail, htail⟩
          rw [← htail, List.getElem?_append_left]
          simp [Nat.min_eq_left (Nat.le_of_lt hu_lt), hj]
        have hwfu := hwf u hu_lt
        cases hru : rules[u] with
        | term ch => rfl
        | seq a b rest =>
          rw [hru] at hwfu
          simp only [evalSingleRLSLPRule]
          apply List.flatMap_congr
          intro j hj
          rw [hpre_eq j (hwfu j hj)]
        | pow base exp =>
          rw [hru] at hwfu
          simp only [evalSingleRLSLPRule]
          rw [hpre_eq base hwfu.1]
      have hwfu := hwf u hu_lt
      cases hru : rules[u] with
      | term ch =>
        have hst_eq : compileRLSLPSym rules vals (fuel + 1) u st =
            { phrases := st.phrases ++ [.lit ch]
              pos := st.pos + 1
              seen := insert u st.seen
              firstPos := fun w => if w = u then st.pos else st.firstPos w } := by
          simp [compileRLSLPSym, hseen, hget_r, hru]
        rw [hst_eq]
        have hval_ch : vals[u]?.getD [] = [ch] := by
          rw [hval_eq, hru]; rfl
        have hT_ch : T[st.pos]? = some ch := by
          have hsub_ch : subslice T st.pos [ch].length = [ch] := by
            simpa [hval_ch] using hsub
          have h0 := getElem?_of_subslice_eq hsub_ch (t := 0) (by simp)
          simpa using h0
        have hpot : rlslpPotential rules (insert u st.seen) = rlslpPotential rules st.seen := by
          unfold rlslpPotential
          rw [Finset.sum_insert hseen, hget_r, hru]
          simp [RLSLPRule.cost]
        refine ⟨⟨[.lit ch], rfl, ⟨hT_ch, rfl⟩⟩,
          by simp [hval_ch],
          Finset.subset_insert u st.seen,
          Finset.mem_insert_self u st.seen,
          fun w hw => ?_, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Or.inr le_rfl
          · exact Or.inl hw'
        · refine ⟨by rw [hval_ch] at hpos_le; simpa using hpos_le, fun w hw => ?_⟩
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · simp only [↓reduceIte, hu_lt, true_and]
            rw [hval_ch] at hsub ⊢
            exact ⟨by simp, hsub⟩
          · have hne : w ≠ u := fun h => hseen (h ▸ hw')
            simp only [hne, ↓reduceIte]
            rcases hinv.2 w hw' with ⟨hw1, hw2, hw3⟩
            exact ⟨hw1, by omega, hw3⟩
        · rw [hpot]
          simp only [List.length_append, List.length_singleton]
          omega
      | seq a b rest =>
        rw [hru] at hwfu hval_eq
        let children := a :: b :: rest
        -- Fold invariant across any suffix `xs` of `children`:
        have hfold : ∀ (xs : List ℕ) (acc : EmitState α),
            (∀ j ∈ xs, j < u) →
            CompileInv T rules vals acc →
            acc.pos + (xs.flatMap (fun j => vals[j]?.getD [])).length ≤ T.length →
            subslice T acc.pos (xs.flatMap (fun j => vals[j]?.getD [])).length =
              xs.flatMap (fun j => vals[j]?.getD []) →
            let acc' := xs.foldl (fun s j => compileRLSLPSym rules vals fuel j s) acc
            (∃ delta, acc'.phrases = acc.phrases ++ delta ∧
              ValidLZ77SelfPartial T acc.pos delta acc'.pos) ∧
            acc'.pos = acc.pos + (xs.flatMap (fun j => vals[j]?.getD [])).length ∧
            acc.seen ⊆ acc'.seen ∧
            (∀ w ∈ acc'.seen, w ∈ acc.seen ∨ w < u) ∧
            CompileInv T rules vals acc' ∧
            acc'.phrases.length + rlslpPotential rules acc.seen =
              acc.phrases.length + rlslpPotential rules acc'.seen + xs.length := by
          intro xs
          induction xs with
          | nil =>
            intro acc _ hacc_inv _ _
            refine ⟨⟨[], by simp, rfl⟩, by simp, Finset.Subset.refl _,
              fun w hw => Or.inl hw, hacc_inv, by simp⟩
          | cons j js ih_xs =>
            intro acc hjs_lt hacc_inv hacc_pos hacc_sub
            have hj_lt_u : j < u := hjs_lt j (List.mem_cons_self ..)
            have hj_lt_fuel : j < fuel := by omega
            have hj_lt_rules : j < rules.length := Nat.lt_trans hj_lt_u hu_lt
            simp only [List.flatMap_cons] at hacc_pos hacc_sub
            rcases subslice_append_split hacc_pos hacc_sub with ⟨hsub_j, hsub_js⟩
            have hj_pos_le : acc.pos + (vals[j]?.getD []).length ≤ T.length := by
              simp only [List.length_append] at hacc_pos; omega
            let mid := compileRLSLPSym rules vals fuel j acc
            have hstep_j := ih j acc hj_lt_fuel hj_lt_rules hacc_inv hj_pos_le hsub_j
            change (∃ delta, mid.phrases = acc.phrases ++ delta ∧
                ValidLZ77SelfPartial T acc.pos delta mid.pos) ∧
              mid.pos = acc.pos + (vals[j]?.getD []).length ∧
              acc.seen ⊆ mid.seen ∧
              j ∈ mid.seen ∧
              (∀ w ∈ mid.seen, w ∈ acc.seen ∨ w ≤ j) ∧
              CompileInv T rules vals mid ∧
              mid.phrases.length + rlslpPotential rules acc.seen =
                acc.phrases.length + rlslpPotential rules mid.seen + 1 at hstep_j
            rcases hstep_j with
              ⟨⟨d₁, hd₁_eq, hd₁_val⟩, hmid_pos, hmid_sub, _, hmid_bound, hmid_inv, hmid_pot⟩
            rw [← hmid_pos] at hsub_js
            have hmid_pos_js :
                mid.pos + (js.flatMap (fun x => vals[x]?.getD [])).length ≤ T.length := by
              simp only [List.length_append] at hacc_pos; omega
            let fin := js.foldl (fun s x => compileRLSLPSym rules vals fuel x s) mid
            have hstep_js := ih_xs mid (fun x hx => hjs_lt x (List.mem_cons_of_mem _ hx))
              hmid_inv hmid_pos_js hsub_js
            change (∃ delta, fin.phrases = mid.phrases ++ delta ∧
                ValidLZ77SelfPartial T mid.pos delta fin.pos) ∧
              fin.pos = mid.pos + (js.flatMap (fun x => vals[x]?.getD [])).length ∧
              mid.seen ⊆ fin.seen ∧
              (∀ w ∈ fin.seen, w ∈ mid.seen ∨ w < u) ∧
              CompileInv T rules vals fin ∧
              fin.phrases.length + rlslpPotential rules mid.seen =
                mid.phrases.length + rlslpPotential rules fin.seen + js.length at hstep_js
            rcases hstep_js with
              ⟨⟨d₂, hd₂_eq, hd₂_val⟩, hfin_pos, hfin_sub, hfin_bound, hfin_inv, hfin_pot⟩
            refine ⟨⟨d₁ ++ d₂, ?_, validLZ77SelfPartial_append hd₁_val hd₂_val⟩,
              ?_, hmid_sub.trans hfin_sub, ?_, hfin_inv, ?_⟩
            · change fin.phrases = acc.phrases ++ (d₁ ++ d₂)
              rw [hd₂_eq, hd₁_eq, List.append_assoc]
            · change fin.pos = _
              rw [hfin_pos, hmid_pos]
              simp [List.length_append, Nat.add_assoc]
            · intro w hw
              rcases hfin_bound w hw with hw_mid | hlt
              · rcases hmid_bound w hw_mid with hw_acc | hle_j
                · exact Or.inl hw_acc
                · exact Or.inr (Nat.lt_of_le_of_lt hle_j hj_lt_u)
              · exact Or.inr hlt
            · change fin.phrases.length + rlslpPotential rules acc.seen =
                acc.phrases.length + rlslpPotential rules fin.seen + (js.length + 1)
              omega
        have hval_seq : vals[u]?.getD [] = children.flatMap (fun j => vals[j]?.getD []) := by
          rw [hval_eq]; rfl
        have hpos_ch : st.pos + (children.flatMap (fun j => vals[j]?.getD [])).length ≤ T.length := by
          rwa [← hval_seq]
        have hsub_ch : subslice T st.pos (children.flatMap (fun j => vals[j]?.getD [])).length =
            children.flatMap (fun j => vals[j]?.getD []) := by
          rwa [← hval_seq]
        let st₁ := children.foldl (fun s j => compileRLSLPSym rules vals fuel j s) st
        have hres := hfold children st hwfu hinv hpos_ch hsub_ch
        change (∃ delta, st₁.phrases = st.phrases ++ delta ∧
            ValidLZ77SelfPartial T st.pos delta st₁.pos) ∧
          st₁.pos = st.pos + (children.flatMap (fun j => vals[j]?.getD [])).length ∧
          st.seen ⊆ st₁.seen ∧
          (∀ w ∈ st₁.seen, w ∈ st.seen ∨ w < u) ∧
          CompileInv T rules vals st₁ ∧
          st₁.phrases.length + rlslpPotential rules st.seen =
            st.phrases.length + rlslpPotential rules st₁.seen + children.length at hres
        rcases hres with ⟨⟨delta, hdelta_eq, hdelta_val⟩, hst₁_pos, hst₁_sub,
          hst₁_bound, hst₁_inv, hst₁_pot⟩
        have hu_not_st₁ : u ∉ st₁.seen := by
          intro hu_in
          rcases hst₁_bound u hu_in with hu_st | hlt
          · exact hseen hu_st
          · exact Nat.lt_irrefl u hlt
        have hst_eq : compileRLSLPSym rules vals (fuel + 1) u st =
            { st₁ with
              seen := insert u st₁.seen
              firstPos := fun w => if w = u then st.pos else st₁.firstPos w } := by
          simp [compileRLSLPSym, hseen, hget_r, hru, st₁, children]
        rw [hst_eq]
        have hpot_ins : rlslpPotential rules (insert u st₁.seen) =
            (1 + rest.length) + rlslpPotential rules st₁.seen := by
          unfold rlslpPotential
          rw [Finset.sum_insert hu_not_st₁, hget_r, hru]
          simp [RLSLPRule.cost]
        refine ⟨⟨delta, hdelta_eq, hdelta_val⟩,
          by rw [hst₁_pos, hval_seq],
          hst₁_sub.trans (Finset.subset_insert u st₁.seen),
          Finset.mem_insert_self u st₁.seen,
          fun w hw => ?_, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Or.inr le_rfl
          · rcases hst₁_bound w hw' with hw_st | hlt
            · exact Or.inl hw_st
            · exact Or.inr (Nat.le_of_lt hlt)
        · refine ⟨hst₁_inv.1, fun w hw => ?_⟩
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · simp only [↓reduceIte, hu_lt, true_and]
            rw [hst₁_pos, ← hval_seq]
            exact ⟨le_rfl, hsub⟩
          · have hne : w ≠ u := fun h => hu_not_st₁ (h ▸ hw')
            simp only [hne, ↓reduceIte]
            exact hst₁_inv.2 w hw'
        · have hch_len : children.length = 2 + rest.length := by simp [children]; omega
          rw [hch_len] at hst₁_pot
          rw [hpot_ins]
          dsimp only
          omega
      | pow base exp =>
        rw [hru] at hwfu hval_eq
        rcases hwfu with ⟨hbase_lt, hexp2⟩
        let W := vals[base]?.getD []
        have hW_pos : 1 ≤ W.length :=
          evalRLSLPRules_pos_length hwf base (Nat.lt_trans hbase_lt hu_lt)
        have hval_pow : vals[u]?.getD [] = (List.replicate exp W).flatten := by
          rw [hval_eq]; rfl
        have hpow_split : (List.replicate exp W).flatten =
            W ++ (List.replicate (exp - 1) W).flatten := by
          rcases exp with _ | k
          · omega
          · simp [List.replicate_succ]
        have hpos_pow : st.pos + (W ++ (List.replicate (exp - 1) W).flatten).length ≤ T.length := by
          rw [← hpow_split, ← hval_pow]; exact hpos_le
        have hsub_pow : subslice T st.pos (W ++ (List.replicate (exp - 1) W).flatten).length =
            W ++ (List.replicate (exp - 1) W).flatten := by
          rw [← hpow_split, ← hval_pow]; exact hsub
        rcases subslice_append_split hpos_pow hsub_pow with ⟨hsub_W, _⟩
        have hpos_W : st.pos + W.length ≤ T.length := by
          simp only [List.length_append] at hpos_pow; omega
        let st₁ := compileRLSLPSym rules vals fuel base st
        have hstep_b := ih base st (by omega) (Nat.lt_trans hbase_lt hu_lt) hinv hpos_W hsub_W
        change (∃ delta, st₁.phrases = st.phrases ++ delta ∧
            ValidLZ77SelfPartial T st.pos delta st₁.pos) ∧
          st₁.pos = st.pos + W.length ∧
          st.seen ⊆ st₁.seen ∧
          base ∈ st₁.seen ∧
          (∀ w ∈ st₁.seen, w ∈ st.seen ∨ w ≤ base) ∧
          CompileInv T rules vals st₁ ∧
          st₁.phrases.length + rlslpPotential rules st.seen =
            st.phrases.length + rlslpPotential rules st₁.seen + 1 at hstep_b
        rcases hstep_b with
          ⟨⟨d₁, hd₁_eq, hd₁_val⟩, hst₁_pos, hst₁_sub, _, hst₁_bound, hst₁_inv, hst₁_pot⟩
        have hu_not_st₁ : u ∉ st₁.seen := by
          intro hu_in
          rcases hst₁_bound u hu_in with hu_st | hle_b
          · exact hseen hu_st
          · omega
        let rem := (exp - 1) * W.length
        have hrem_pos : 1 ≤ rem := Nat.mul_pos (by omega) hW_pos
        have hval_len : (vals[u]?.getD []).length = W.length + rem := by
          rw [hval_pow, hpow_split, List.length_append, List.length_flatten,
            List.map_replicate, List.sum_replicate, Nat.nsmul_eq_mul]
        have hst_eq : compileRLSLPSym rules vals (fuel + 1) u st =
            { phrases := st₁.phrases ++ [.copy st.pos rem]
              pos := st₁.pos + rem
              seen := insert u st₁.seen
              firstPos := fun w => if w = u then st.pos else st₁.firstPos w } := by
          simp [compileRLSLPSym, hseen, hget_r, hru, st₁, W, rem]
        rw [hst_eq]
        have hcopy_val : ValidLZ77SelfPartial T st₁.pos [.copy st.pos rem] (st₁.pos + rem) := by
          refine ⟨hrem_pos, by omega, by omega, fun t ht => ?_, rfl⟩
          have hflat_len : ((List.replicate exp W).flatten).length = W.length + rem := by
            rw [← hval_pow, hval_len]
          have hsub_flat :
              subslice T st.pos ((List.replicate exp W).flatten).length =
                (List.replicate exp W).flatten := by
            rw [hflat_len, ← hval_len, hsub, hval_pow]
          have h1 := getElem?_of_subslice_eq hsub_flat (t := W.length + t) (by omega)
          have h2 := getElem?_of_subslice_eq hsub_flat (t := t) (by omega)
          rw [hst₁_pos, Nat.add_assoc, h1, h2]
          exact getElem?_replicate_flatten_shift W hexp2 t ht
        have hpot_ins : rlslpPotential rules (insert u st₁.seen) =
            1 + rlslpPotential rules st₁.seen := by
          unfold rlslpPotential
          rw [Finset.sum_insert hu_not_st₁, hget_r, hru]
          simp [RLSLPRule.cost]
        refine ⟨⟨d₁ ++ [.copy st.pos rem], ?_, validLZ77SelfPartial_append hd₁_val hcopy_val⟩,
          by dsimp only; omega,
          hst₁_sub.trans (Finset.subset_insert u st₁.seen),
          Finset.mem_insert_self u st₁.seen,
          fun w hw => ?_, ?_, ?_⟩
        · rw [hd₁_eq, List.append_assoc]
        · rcases Finset.mem_insert.mp hw with rfl | hw'
          · exact Or.inr le_rfl
          · rcases hst₁_bound w hw' with hw_st | hle_b
            · exact Or.inl hw_st
            · exact Or.inr (Nat.le_trans hle_b (Nat.le_of_lt hbase_lt))
        · refine ⟨by dsimp only; omega, fun w hw => ?_⟩
          rcases Finset.mem_insert.mp hw with rfl | hw'
          · simp only [↓reduceIte, hu_lt, true_and]
            exact ⟨by omega, hsub⟩
          · have hne : w ≠ u := fun h => hu_not_st₁ (h ▸ hw')
            simp only [hne, ↓reduceIte]
            rcases hst₁_inv.2 w hw' with ⟨hw1, hw2, hw3⟩
            exact ⟨hw1, by omega, hw3⟩
        · dsimp only
          simp only [List.length_append, List.length_singleton]
          rw [hpot_ins]
          omega

/-- Helper: sum of rule costs over `Finset.range rules.length` equals `rlslpTotalCost rules`. -/
private theorem sum_range_ruleCost {α : Type*} (rules : List (RLSLPRule α)) :
    (Finset.range rules.length).sum
      (fun u => match rules[u]? with | some r => r.cost | none => 0) =
    rlslpTotalCost rules := by
  unfold rlslpTotalCost
  induction rules using List.reverseRecOn with
  | nil => simp
  | append_singleton rs r ih =>
    simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
      List.sum_append, List.sum_singleton]
    rw [Finset.sum_range_succ]
    have hleft : (Finset.range rs.length).sum
        (fun u => match (rs ++ [r])[u]? with | some x => x.cost | none => 0) =
        (Finset.range rs.length).sum
        (fun u => match rs[u]? with | some x => x.cost | none => 0) := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [List.getElem?_append_left (Finset.mem_range.mp hu)]
    have hlast : (match (rs ++ [r])[rs.length]? with | some x => x.cost | none => 0) = r.cost := by
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]
      rfl
    rw [hleft, hlast, ih]

/-- Helper: for any subset `seen ⊆ Finset.range rules.length` containing at least one element
`u₀ ∈ seen`, `rlslpPotential rules seen + 1 ≤ rlslpTotalCost rules`. -/
private theorem rlslpPotential_add_one_le_totalCost {α : Type*} (rules : List (RLSLPRule α))
    {seen : Finset ℕ} (hsub : ∀ w ∈ seen, w < rules.length)
    {u₀ : ℕ} (hu₀ : u₀ ∈ seen) :
    rlslpPotential rules seen + 1 ≤ rlslpTotalCost rules := by
  let f : ℕ → ℕ := fun u => match rules[u]? with | some r => r.cost | none => 0
  let g : ℕ → ℕ := fun u => match rules[u]? with | some r => r.cost - 1 | none => 0
  have hfg : ∀ u ∈ seen, g u + 1 = f u := by
    intro u hu
    have hlt := hsub u hu
    dsimp only [f, g]
    rw [List.getElem?_eq_getElem hlt]
    dsimp only
    have hc := (rules[u]).one_le_cost
    omega
  have h1 : rlslpPotential rules seen + 1 ≤ seen.sum f := by
    have hpot_eq : rlslpPotential rules seen = seen.sum g := rfl
    have heq₀ : g u₀ + 1 = f u₀ := hfg u₀ hu₀
    have hle_rest : (seen.erase u₀).sum g ≤ (seen.erase u₀).sum f := by
      apply Finset.sum_le_sum
      intro w hw
      have hw_eq := hfg w (Finset.mem_of_mem_erase hw)
      change g w ≤ f w
      rw [← hw_eq]
      exact Nat.le_succ (g w)
    have hsum_g : seen.sum g = g u₀ + (seen.erase u₀).sum g := by
      conv_lhs => rw [← Finset.insert_erase hu₀]
      exact Finset.sum_insert (Finset.notMem_erase u₀ seen)
    have hsum_f : seen.sum f = f u₀ + (seen.erase u₀).sum f := by
      conv_lhs => rw [← Finset.insert_erase hu₀]
      exact Finset.sum_insert (Finset.notMem_erase u₀ seen)
    rw [hpot_eq, hsum_g, hsum_f]
    calc (g u₀ + (seen.erase u₀).sum g) + 1
        = (g u₀ + 1) + (seen.erase u₀).sum g := by ring
      _ = f u₀ + (seen.erase u₀).sum g := by rw [heq₀]
      _ ≤ f u₀ + (seen.erase u₀).sum f := Nat.add_le_add_left hle_rest _
  have h2 : seen.sum f ≤ (Finset.range rules.length).sum f := by
    apply Finset.sum_le_sum_of_subset
    intro w hw
    exact Finset.mem_range.mpr (hsub w hw)
  exact h1.trans (h2.trans (sum_range_ruleCost rules).le)

/-- **Navarro '21 Run-Length Grammar to Self-Overlapping LZ77 Bound (`navarro21_z_self_le_g_rl`):**
For every string `T : List α`, `lz77SelfSize T ≤ rlslpSize T` (`z_self(T) ≤ g_rl(T)`, Navarro 2021,
Part I `doi:10.1145/3434399`, Section 3.5). -/
theorem navarro21_z_self_le_g_rl {α : Type*} (T : List α) :
    lz77SelfSize T ≤ rlslpSize T := by
  obtain ⟨rules, hv, hcost⟩ := exists_validRLSLP_cost_eq T
  rw [← hcost]
  rcases hv with ⟨rfl, rfl⟩ | ⟨hrne, hwf, heval⟩
  · have hnil : ValidLZ77Self ([] : List α) [] := rfl
    calc lz77SelfSize ([] : List α) ≤ ([] : List (MacroPhrase α)).length :=
          lz77SelfSize_le_of_valid hnil
      _ = rlslpTotalCost ([] : List (RLSLPRule α)) := rfl
  · let vals := evalRLSLPRules rules
    let u₀ := rules.length - 1
    have hu₀_lt : u₀ < rules.length := by
      have hp := List.length_pos_iff.mpr hrne; omega
    have hval_T : vals[u₀]?.getD [] = T := by
      dsimp only [vals, u₀]
      rw [heval]; rfl
    let st₀ : EmitState α := { phrases := [], pos := 0, seen := ∅, firstPos := fun _ => 0 }
    have hinv₀ : CompileInv T rules vals st₀ := ⟨Nat.zero_le _, by simp [st₀]⟩
    have hpos₀ : st₀.pos + (vals[u₀]?.getD []).length ≤ T.length := by
      simp [st₀, hval_T]
    have hsub₀ : subslice T st₀.pos (vals[u₀]?.getD []).length = vals[u₀]?.getD [] := by
      simp [st₀, hval_T]
    let stF := compileRLSLPSym rules vals rules.length u₀ st₀
    have hspec := compileRLSLPSym_spec hwf rules.length u₀ st₀ hu₀_lt hu₀_lt hinv₀ hpos₀ hsub₀
    change (∃ delta, stF.phrases = st₀.phrases ++ delta ∧
        ValidLZ77SelfPartial T st₀.pos delta stF.pos) ∧
      stF.pos = st₀.pos + (vals[u₀]?.getD []).length ∧
      st₀.seen ⊆ stF.seen ∧
      u₀ ∈ stF.seen ∧
      (∀ w ∈ stF.seen, w ∈ st₀.seen ∨ w ≤ u₀) ∧
      CompileInv T rules vals stF ∧
      stF.phrases.length + rlslpPotential rules st₀.seen =
        st₀.phrases.length + rlslpPotential rules stF.seen + 1 at hspec
    rcases hspec with
      ⟨⟨delta, hdelta_eq, hdelta_val⟩, hstF_pos, _, hu₀_in, _, hstF_inv, hstF_pot⟩
    have hdelta_eq' : stF.phrases = delta := by simpa [st₀] using hdelta_eq
    have hstF_pos' : stF.pos = T.length := by
      rw [hstF_pos, hval_T]; simp [st₀]
    have hvalid_lz : ValidLZ77Self T stF.phrases := by
      unfold ValidLZ77Self
      rw [hdelta_eq']
      simpa [st₀, hstF_pos'] using hdelta_val
    have hpot₀ : rlslpPotential rules st₀.seen = 0 := by simp [st₀, rlslpPotential]
    rw [hpot₀, Nat.add_zero] at hstF_pot
    simp only [st₀, List.length_nil, Nat.zero_add] at hstF_pot
    have hbound : stF.phrases.length ≤ rlslpTotalCost rules := by
      rw [hstF_pot]
      exact rlslpPotential_add_one_le_totalCost rules
        (fun w hw => (hstF_inv.2 w hw).1) hu₀_in
    exact (lz77SelfSize_le_of_valid hvalid_lz).trans hbound

/-- **Complete Repetitiveness Measures Inequality Hierarchy
(`kp18_navarro21_repetitiveness_hierarchy`):**
For every finite string `T : List α` over a decidable alphabet,
`δ(T) ≤ γ(T) ≤ b(T) ≤ z_self(T) ≤ g_rl(T) ≤ g(T)`
(Kempa & Prezza 2018 `doi:10.1145/3188745.3188814`; Kociumaka, Navarro, & Prezza 2023
`doi:10.1109/TIT.2022.3224382`; Navarro 2021 `doi:10.1145/3434399`). -/
theorem kp18_navarro21_repetitiveness_hierarchy {α : Type*} [DecidableEq α] (T : List α) :
    deltaRat T ≤ (minAttractorSize T : ℚ) ∧
    minAttractorSize T ≤ bmsSize T ∧
    bmsSize T ≤ lz77SelfSize T ∧
    lz77SelfSize T ≤ rlslpSize T ∧
    rlslpSize T ≤ slpSize T :=
  ⟨knp23_delta_le_gamma T,
   kp18_gamma_le_b T,
   bms_le_lz77Self T,
   navarro21_z_self_le_g_rl T,
   rlslp_le_slp T⟩

/-! ## Section 4: P2 Catch #6 Counterexample `z_no(a^{1024}) = 11 > g_rl(a^{1024}) = 3` -/

/-- Helper: from destination offset `dst ≥ 1`, `k` non-self-overlapping LZ77 phrases reach at most
`dst * 2 ^ k`. -/
private theorem validLZ77NoPartial_endPos_le {α : Type*} {T : List α} :
    ∀ (ps : List (MacroPhrase α)) {dst endPos : ℕ},
      1 ≤ dst → ValidLZ77NoPartial T dst ps endPos → endPos ≤ dst * 2 ^ ps.length
  | [], dst, endPos, _, h => by
      simp only [ValidLZ77NoPartial, List.length_nil, Nat.pow_zero, Nat.mul_one] at h ⊢
      omega
  | .lit _ :: rest, dst, endPos, hdst, ⟨_, hrest⟩ => by
      have ih := validLZ77NoPartial_endPos_le rest (by omega : 1 ≤ dst + 1) hrest
      have h2 : (dst + 1) * 2 ^ rest.length ≤ dst * 2 ^ (rest.length + 1) := by
        rw [Nat.pow_succ]
        have hmul : dst + 1 ≤ dst * 2 := by omega
        calc (dst + 1) * 2 ^ rest.length
            ≤ (dst * 2) * 2 ^ rest.length := Nat.mul_le_mul_right _ hmul
          _ = dst * (2 ^ rest.length * 2) := by ring
      exact ih.trans h2
  | .copy src len :: rest, dst, endPos, hdst, ⟨_, hno, _, _, hrest⟩ => by
      have ih := validLZ77NoPartial_endPos_le rest (by omega : 1 ≤ dst + len) hrest
      have h2 : (dst + len) * 2 ^ rest.length ≤ dst * 2 ^ (rest.length + 1) := by
        rw [Nat.pow_succ]
        have hmul : dst + len ≤ dst * 2 := by omega
        calc (dst + len) * 2 ^ rest.length
            ≤ (dst * 2) * 2 ^ rest.length := Nat.mul_le_mul_right _ hmul
          _ = dst * (2 ^ rest.length * 2) := by ring
      exact ih.trans h2

/-- Universal exponential length cap for non-self-overlapping LZ77: any nonempty parsing `ps` of `T`
satisfies `T.length ≤ 2 ^ (ps.length - 1)`. -/
theorem lz77No_length_le_two_pow_pred {α : Type*} {T : List α} {ps : List (MacroPhrase α)}
    (hne : ps ≠ []) (hvalid : ValidLZ77No T ps) :
    T.length ≤ 2 ^ (ps.length - 1) := by
  cases ps with
  | nil => exact False.elim (hne rfl)
  | cons p₀ rest =>
    cases p₀ with
    | lit ch =>
      have h := validLZ77NoPartial_endPos_le rest le_rfl hvalid.2
      simpa using h
    | copy src len =>
      rcases hvalid with ⟨hl, hno, _, _, _⟩
      omega

/-- Explicit dyadic non-self-overlapping LZ77 parsing `[lit a, copy 0 1, copy 0 2, ..., copy 0 2^{d-1}]`
of `a^{2^d}` using `d + 1` phrases. -/
def dyadicUnaryLZ77No {α : Type*} (a : α) (d : ℕ) : List (MacroPhrase α) :=
  MacroPhrase.lit a :: (List.range d).map (fun j => MacroPhrase.copy 0 (2 ^ j))

/-- Validity of `dyadicUnaryLZ77No a d` on `List.replicate (2 ^ d) a`. -/
theorem validLZ77No_dyadicUnary {α : Type*} (a : α) (d : ℕ) :
    ValidLZ77No (List.replicate (2 ^ d) a) (dyadicUnaryLZ77No a d) := by
  have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
  unfold ValidLZ77No dyadicUnaryLZ77No
  refine ⟨by rw [List.getElem?_replicate_of_lt (by omega)], ?_⟩
  have htail : ∀ (k : ℕ), k ≤ d →
      ValidLZ77NoPartial (List.replicate (2 ^ d) a) (2 ^ k)
        (((List.range d).drop k).map (fun j => MacroPhrase.copy 0 (2 ^ j))) (2 ^ d) := by
    intro k hk
    induction hdiff : d - k generalizing k with
    | zero =>
      have hkd : k = d := by omega
      subst hkd
      rw [List.drop_eq_nil_of_le (by simp)]
      rfl
    | succ rem ih =>
      have hlt : k < d := by omega
      have hdrop : (List.range d).drop k = k :: (List.range d).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt]), List.getElem_range]
      rw [hdrop, List.map_cons]
      have hpow_le : 2 ^ (k + 1) ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      have hdouble : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by ring
      refine ⟨Nat.one_le_two_pow, by omega, by simp; omega, fun t ht => ?_, ?_⟩
      · rw [Nat.zero_add, List.getElem?_replicate_of_lt (by omega),
          List.getElem?_replicate_of_lt (by omega)]
      · rw [hdouble]
        exact ih (k + 1) (by omega) (by omega)
  simpa using htail 0 (Nat.zero_le d)

/-- Exact evaluation `lz77NoSize (List.replicate (2 ^ d) a) = d + 1` for every `d : ℕ`. -/
theorem lz77NoSize_replicate_two_pow {α : Type*} (a : α) (d : ℕ) :
    lz77NoSize (List.replicate (2 ^ d) a) = d + 1 := by
  apply le_antisymm
  · have hv := validLZ77No_dyadicUnary a d
    have hlen : (dyadicUnaryLZ77No a d).length = d + 1 := by simp [dyadicUnaryLZ77No]
    rw [← hlen]
    exact lz77NoSize_le_of_valid hv
  · obtain ⟨ps, hv, hlen⟩ := exists_validLZ77No_length_eq (List.replicate (2 ^ d) a)
    rw [← hlen]
    have hne : ps ≠ [] := by
      rintro rfl
      simp only [ValidLZ77No, ValidLZ77NoPartial, List.length_replicate] at hv
      have hp : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    have hcap := lz77No_length_le_two_pow_pred hne hv
    have hps_pos : 1 ≤ ps.length := List.length_pos_iff.mpr hne
    simp only [List.length_replicate] at hcap
    by_contra hlt
    have hle : ps.length - 1 < d := by omega
    have hpow_lt : 2 ^ (ps.length - 1) < 2 ^ d :=
      Nat.pow_lt_pow_right (by decide : 1 < 2) hle
    omega

/-- Exact evaluation `lz77SelfSize (List.replicate n a) = 2` for every `n ≥ 2`. -/
theorem lz77SelfSize_replicate {α : Type*} (a : α) {n : ℕ} (hn : 2 ≤ n) :
    lz77SelfSize (List.replicate n a) = 2 := by
  apply le_antisymm
  · let ps : List (MacroPhrase α) := [.lit a, .copy 0 (n - 1)]
    have hv : ValidLZ77Self (List.replicate n a) ps := by
      refine ⟨List.getElem?_replicate_of_lt (by omega),
        by omega, by omega, by simp; omega, fun t ht => ?_, ?_⟩
      · rw [Nat.zero_add, List.getElem?_replicate_of_lt (by omega),
          List.getElem?_replicate_of_lt (by omega)]
      · dsimp only [ValidLZ77SelfPartial]
        simp only [List.length_replicate]
        omega
    exact lz77SelfSize_le_of_valid hv
  · obtain ⟨ps, hv, hlen⟩ := exists_validLZ77Self_length_eq (List.replicate n a)
    rw [← hlen]
    cases ps with
    | nil =>
      simp only [ValidLZ77Self, ValidLZ77SelfPartial, List.length_replicate] at hv; omega
    | cons p₀ rest =>
      cases rest with
      | nil =>
        cases p₀ with
        | lit _ =>
          simp only [ValidLZ77Self, ValidLZ77SelfPartial, List.length_replicate] at hv; omega
        | copy _ _ =>
          rcases hv with ⟨_, hlt, _, _, _⟩; omega
      | cons _ _ =>
        simp

/-- Helper: every element of a `List ℕ` is bounded by the list sum. -/
private theorem mem_le_list_sum : ∀ {xs : List ℕ} {x : ℕ}, x ∈ xs → x ≤ xs.sum
  | [], _, h => by cases h
  | y :: ys, x, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | hmem
      · simp
      · have ih := mem_le_list_sum hmem
        simp only [List.sum_cons]
        omega

/-- Exact evaluation `rlslpSize (List.replicate n a) = 3` for every `n ≥ 2`. -/
theorem rlslpSize_replicate {α : Type*} (a : α) {n : ℕ} (hn : 2 ≤ n) :
    rlslpSize (List.replicate n a) = 3 := by
  apply le_antisymm
  · let rs : List (RLSLPRule α) := [.term a, .pow 0 n]
    have hv : ValidRLSLP (List.replicate n a) rs := by
      refine Or.inr ⟨by simp [rs], ?_, ?_⟩
      · intro i hi
        have hcases : i = 0 ∨ i = 1 := by simp [rs] at hi; omega
        rcases hcases with rfl | rfl
        · trivial
        · exact ⟨by decide, hn⟩
      · simp only [rs, evalRLSLPRules, List.foldl, evalSingleRLSLPRule, List.nil_append]
        simp
    have hcost : rlslpTotalCost rs = 3 := by rfl
    rw [← hcost]
    exact rlslpSize_le_of_valid hv
  · obtain ⟨rs, hv, hcost⟩ := exists_validRLSLP_cost_eq (List.replicate n a)
    rw [← hcost]
    rcases hv with ⟨_, hnil⟩ | ⟨hrne, hwf, heval⟩
    · have hl := congrArg List.length hnil; simp at hl; omega
    · cases rs with
      | nil => exact False.elim (hrne rfl)
      | cons r₀ rest =>
        have hw₀ := hwf 0 (by simp)
        have hr₀_term : ∃ c, r₀ = RLSLPRule.term c := by
          cases r₀ with
          | term c => exact ⟨c, rfl⟩
          | seq a' b' rs' =>
            exfalso; exact Nat.not_lt_zero a' (hw₀ a' (List.mem_cons_self ..))
          | pow b' e' =>
            exfalso; exact Nat.not_lt_zero b' hw₀.1
        rcases hr₀_term with ⟨c₀, rfl⟩
        -- Not every rule in `r₀ :: rest` can be `.term _`, else the last rule expands to length `1 < n`.
        have hex_nonterm : ∃ r ∈ rest, 2 ≤ r.cost := by
          by_contra hall
          have hlast_lt : (RLSLPRule.term c₀ :: rest).length - 1 <
              (RLSLPRule.term c₀ :: rest).length := by simp
          rw [getElem?_evalRLSLPRules _ hlast_lt, Option.some.injEq] at heval
          have hlast_rule : ∃ c, (RLSLPRule.term c₀ :: rest)[(RLSLPRule.term c₀ :: rest).length - 1] =
              RLSLPRule.term c := by
            cases rest using List.reverseRecOn with
            | nil => exact ⟨c₀, rfl⟩
            | append_singleton mid rl _ =>
              have hmem_rl : rl ∈ mid ++ [rl] := by simp
              cases rl with
              | term cl =>
                exact ⟨cl, by simp⟩
              | seq a' b' rs' =>
                exfalso; exact hall ⟨.seq a' b' rs', hmem_rl, by simp [RLSLPRule.cost]⟩
              | pow b' e' =>
                exfalso; exact hall ⟨.pow b' e', hmem_rl, by simp [RLSLPRule.cost]⟩
          rcases hlast_rule with ⟨cl, hrl⟩
          rw [hrl] at heval
          have hlen_eq := congrArg List.length heval
          simp [evalSingleRLSLPRule] at hlen_eq
          omega
        rcases hex_nonterm with ⟨r₁, hr₁_mem, hr₁_cost⟩
        unfold rlslpTotalCost
        rw [List.map_cons, List.sum_cons]
        have hsum_ge : r₁.cost ≤ (rest.map RLSLPRule.cost).sum :=
          mem_le_list_sum (List.mem_map_of_mem hr₁_mem)
        simp only [RLSLPRule.cost]
        omega

/-- **Mandatory Variant-Pinning Counterexample (`lz77No_vs_rlslp_a1024_counterexample`):**
On `a^{1024} = List.replicate 1024 true`, non-self-overlapping LZ77 requires
`lz77NoSize (a^{1024}) = 11 > 3 = rlslpSize (a^{1024})`, falsifying `z_no(T) ≤ g_rl(T)`, whereas
self-overlapping LZ77 satisfies `lz77SelfSize (a^{1024}) = 2 ≤ 3 = rlslpSize (a^{1024})`. -/
theorem lz77No_vs_rlslp_a1024_counterexample :
    lz77NoSize (List.replicate 1024 true) = 11 ∧
    rlslpSize (List.replicate 1024 true) = 3 ∧
    lz77SelfSize (List.replicate 1024 true) = 2 ∧
    rlslpSize (List.replicate 1024 true) < lz77NoSize (List.replicate 1024 true) := by
  have h1024 : (1024 : ℕ) = 2 ^ 10 := by norm_num
  have hno : lz77NoSize (List.replicate 1024 true) = 11 := by
    rw [h1024]; exact lz77NoSize_replicate_two_pow true 10
  have hgrl : rlslpSize (List.replicate 1024 true) = 3 :=
    rlslpSize_replicate true (by norm_num)
  have hself : lz77SelfSize (List.replicate 1024 true) = 2 :=
    lz77SelfSize_replicate true (by norm_num)
  exact ⟨hno, hgrl, hself, by omega⟩

/-! ## Section 5: Fibonacci `z_self(F_k) = k - 1` vs. `b(F_k) ≤ 4` (`z_self / b = Ω(log n)`) -/

/-- Finite standard Fibonacci words `F_k` over `Bool` (`true` represents `a`, `false` represents `b`):
`F_1 = [b]`, `F_2 = [a]`, and `F_{k+3} = F_{k+2} ++ F_{k+1}` (`|F_1| = 1, |F_2| = 1, |F_3| = 2,
|F_4| = 3, |F_5| = 5, ..., |F_{12}| = 144`). -/
def fibWord : ℕ → List Bool
  | 0 => []
  | 1 => [false]
  | 2 => [true]
  | k + 3 => fibWord (k + 2) ++ fibWord (k + 1)

/-- Length recurrence `(fibWord (k + 3)).length = (fibWord (k + 2)).length + (fibWord (k + 1)).length`. -/
theorem length_fibWord_add_three (k : ℕ) :
    (fibWord (k + 3)).length = (fibWord (k + 2)).length + (fibWord (k + 1)).length := by
  change (fibWord (k + 2) ++ fibWord (k + 1)).length = _
  exact List.length_append

/-- Fibonacci substitution `φ(a) = ab`, `φ(b) = a` (`true ↦ [true, false]`, `false ↦ [true]`). -/
def fibMorph (c : Bool) : List Bool :=
  if c then [true, false] else [true]

/-- Extension of `fibMorph` to words `W.flatMap fibMorph`. -/
def fibMorphWord (W : List Bool) : List Bool :=
  W.flatMap fibMorph

/-- Homomorphism property `fibMorphWord (U ++ V) = fibMorphWord U ++ fibMorphWord V`. -/
@[simp]
theorem fibMorphWord_append (U V : List Bool) :
    fibMorphWord (U ++ V) = fibMorphWord U ++ fibMorphWord V := by
  simp [fibMorphWord]

/-- Morphic generation of standard Fibonacci words: `fibMorphWord (fibWord k) = fibWord (k + 1)`
for every `k ≥ 1`. -/
theorem fibMorphWord_fibWord : ∀ {k : ℕ}, 1 ≤ k → fibMorphWord (fibWord k) = fibWord (k + 1)
  | 1, _ => rfl
  | 2, _ => rfl
  | k + 3, _ => by
      have ih1 := fibMorphWord_fibWord (k := k + 2) (by omega)
      have ih2 := fibMorphWord_fibWord (k := k + 1) (by omega)
      change fibMorphWord (fibWord (k + 2) ++ fibWord (k + 1)) =
        fibWord (k + 3) ++ fibWord (k + 2)
      rw [fibMorphWord_append, ih1, ih2]

/-- Prefix property `fibWord k <+: fibWord (k + 1)` for all `k ≥ 2`. -/
theorem fibWord_prefix_succ : ∀ {k : ℕ}, 2 ≤ k → fibWord k <+: fibWord (k + 1)
  | 2, _ => ⟨[false], rfl⟩
  | k + 3, _ => List.prefix_append (fibWord (k + 3)) (fibWord (k + 2))

/-- Transitive prefix property `fibWord j <+: fibWord k` for `2 ≤ j ≤ k`. -/
theorem fibWord_prefix_of_le {j k : ℕ} (hj : 2 ≤ j) (hjk : j ≤ k) :
    fibWord j <+: fibWord k := by
  induction hjk with
  | refl => exact List.prefix_rfl
  | @step m hjm ih =>
    have hjm' : j ≤ m := hjm
    exact ih.trans (fibWord_prefix_succ (by omega))

/-- Positivity and lower bounds on `(fibWord k).length`. -/
theorem length_fibWord_ge :
    (∀ k, 1 ≤ k → 1 ≤ (fibWord k).length) ∧
    (∀ k, 3 ≤ k → 2 ≤ (fibWord k).length) ∧
    (∀ k, 4 ≤ k → 3 ≤ (fibWord k).length) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | _ | m
      · omega
      · decide
      · decide
      · have h1 := ih (m + 2) (by omega) (by omega)
        rw [length_fibWord_add_three m]; omega
  · intro k hk
    have hp := (fibWord_prefix_of_le (j := 3) (by omega) hk).length_le
    have h3 : (fibWord 3).length = 2 := rfl
    omega
  · intro k hk
    have hp := (fibWord_prefix_of_le (j := 4) (by omega) hk).length_le
    have h4 : (fibWord 4).length = 3 := rfl
    omega

/-- Exponential growth `(fibWord (2 * m + 2)).length ≥ 2 ^ m`, giving `k = Θ(log |F_k|)`. -/
theorem two_pow_le_length_fibWord : ∀ (m : ℕ), 2 ^ m ≤ (fibWord (2 * m + 2)).length
  | 0 => by decide
  | m + 1 => by
      have ih := two_pow_le_length_fibWord m
      have hidx : 2 * (m + 1) + 2 = (2 * m + 1) + 3 := by omega
      have h1 : (2 * m + 1) + 1 = 2 * m + 2 := by omega
      rw [hidx, length_fibWord_add_three (2 * m + 1), h1]
      have hlen2 : (fibWord ((2 * m + 1) + 2)).length =
          (fibWord (2 * m + 2)).length + (fibWord (2 * m + 1)).length :=
        length_fibWord_add_three (2 * m)
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      omega

/-- Coprimality of consecutive Fibonacci word lengths:
`Nat.Coprime (fibWord (k + 1)).length (fibWord k).length` for all `k ≥ 1`. -/
theorem coprime_length_fibWord :
    ∀ {k : ℕ}, 1 ≤ k → Nat.Coprime (fibWord (k + 1)).length (fibWord k).length
  | 1, _ => by decide
  | k + 2, _ => by
      have ih := coprime_length_fibWord (k := k + 1) (by omega)
      have hlen : (fibWord (k + 3)).length =
          (fibWord (k + 2)).length + (fibWord (k + 1)).length :=
        length_fibWord_add_three k
      rw [hlen, Nat.coprime_self_add_left]
      exact ih.symm

/-- Fine–Wilf near-commutativity of consecutive Fibonacci words: for every `k ≥ 2`,
`fibWord (k + 1) ++ fibWord k` and `fibWord k ++ fibWord (k + 1)` share an identical prefix of
length `|F_{k+1}| + |F_k| - 2` and differ only by swapping their final 2-character suffix. -/
theorem fibWord_near_comm :
    ∀ {k : ℕ}, 2 ≤ k →
      ∃ P : List Bool,
        fibWord (k + 1) ++ fibWord k =
          P ++ (if k % 2 = 0 then [false, true] else [true, false]) ∧
        fibWord k ++ fibWord (k + 1) =
          P ++ (if k % 2 = 0 then [true, false] else [false, true])
  | 2, _ => ⟨[true], rfl, rfl⟩
  | k + 3, _ => by
      rcases fibWord_near_comm (k := k + 2) (by omega) with ⟨P, h1, h2⟩
      refine ⟨fibMorphWord P ++ [true], ?_, ?_⟩
      · have hL : fibWord (k + 4) ++ fibWord (k + 3) =
            fibMorphWord (fibWord (k + 3) ++ fibWord (k + 2)) := by
          rw [fibMorphWord_append,
            fibMorphWord_fibWord (k := k + 3) (by omega),
            fibMorphWord_fibWord (k := k + 2) (by omega)]
        change fibWord (k + 4) ++ fibWord (k + 3) = _
        rw [hL, h1, fibMorphWord_append]
        by_cases hev : (k + 2) % 2 = 0
        · have hodd : ¬ ((k + 3) % 2 = 0) := by omega
          simp only [hev, hodd, ↓reduceIte]
          rw [List.append_assoc]; rfl
        · have hev' : (k + 3) % 2 = 0 := by omega
          simp only [hev, hev', ↓reduceIte]
          rw [List.append_assoc]; rfl
      · have hR : fibWord (k + 3) ++ fibWord (k + 4) =
            fibMorphWord (fibWord (k + 2) ++ fibWord (k + 3)) := by
          rw [fibMorphWord_append,
            fibMorphWord_fibWord (k := k + 2) (by omega),
            fibMorphWord_fibWord (k := k + 3) (by omega)]
        change fibWord (k + 3) ++ fibWord (k + 4) = _
        rw [hR, h2, fibMorphWord_append]
        by_cases hev : (k + 2) % 2 = 0
        · have hodd : ¬ ((k + 3) % 2 = 0) := by omega
          simp only [hev, hodd, ↓reduceIte]
          rw [List.append_assoc]; rfl
        · have hev' : (k + 3) % 2 = 0 := by omega
          simp only [hev, hev', ↓reduceIte]
          rw [List.append_assoc]; rfl

/-- Helper: if `a ≤ b` and `a % n = b % n`, then `n ∣ b - a`. -/
private theorem dvd_sub_of_mod_eq {a b n : ℕ} (hle : a ≤ b) (hmod : a % n = b % n) :
    n ∣ b - a := by
  refine ⟨b / n - a / n, ?_⟩
  have ha := Nat.div_add_mod a n
  have hb := Nat.div_add_mod b n
  rw [hmod] at ha
  have hmul_le : n * (a / n) ≤ n * (b / n) := by omega
  rw [Nat.mul_sub]
  omega

/-- Helper: under `Nat.Coprime p n` (`n ≥ 2`), iterating `i ↦ (i + p) % n` from any `i < n` hits
`n - 1`, yielding a depth function `depth : ℕ → ℕ` with `depth ((i + p) % n) < depth i` for every
`i < n - 2`. -/
private theorem exists_coprime_rotation_depth {p n : ℕ} (hn : 3 ≤ n) (hcop : Nat.Coprime p n) :
    ∃ depth : ℕ → ℕ, ∀ i < n - 2, depth ((i + p) % n) < depth i := by
  classical
  have hn_pos : 0 < n := by omega
  have hhit : ∀ i : ℕ, ∃ d : ℕ, n - 2 ≤ (i + d * p) % n := by
    intro i
    let g : Fin n → Fin n := fun d => ⟨(i + d.1 * p) % n, Nat.mod_lt _ hn_pos⟩
    have hinj : Function.Injective g := by
      intro d₁ d₂ heq
      have hmod : (i + d₁.1 * p) % n = (i + d₂.1 * p) % n := congrArg Fin.val heq
      have hclose : ∀ x y : Fin n, x.1 ≤ y.1 →
          (i + x.1 * p) % n = (i + y.1 * p) % n → x = y := by
        intro x y hle hm
        have hdvd1 : n ∣ (i + y.1 * p) - (i + x.1 * p) :=
          dvd_sub_of_mod_eq (Nat.add_le_add_left (Nat.mul_le_mul_right p hle) i) hm
        have hdiff : (i + y.1 * p) - (i + x.1 * p) = (y.1 - x.1) * p := by
          rw [Nat.add_sub_add_left, ← Nat.sub_mul]
        rw [hdiff] at hdvd1
        have hdvd2 : n ∣ y.1 - x.1 := hcop.symm.dvd_of_dvd_mul_right hdvd1
        have hzero : y.1 - x.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd2 (by omega)
        exact Fin.ext (by omega)
      rcases le_total d₁.1 d₂.1 with hle | hle
      · exact hclose d₁ d₂ hle hmod
      · exact (hclose d₂ d₁ hle hmod.symm).symm
    have himg : Finset.univ.image g = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
        (by rw [Finset.card_image_of_injective _ hinj])
    have hmem : (⟨n - 1, by omega⟩ : Fin n) ∈ Finset.univ.image g :=
      himg.symm ▸ Finset.mem_univ _
    rcases Finset.mem_image.mp hmem with ⟨d, _, hd⟩
    refine ⟨d.1, ?_⟩
    have hv := congrArg Fin.val hd
    dsimp only [g] at hv
    omega
  let depth : ℕ → ℕ := fun i => Nat.find (hhit i)
  refine ⟨depth, fun i hi => ?_⟩
  have hspec := Nat.find_spec (hhit i)
  have hpos_d : 1 ≤ depth i := by
    by_contra h0
    have hd0 : depth i = 0 := by omega
    dsimp only [depth] at hd0
    rw [hd0, Nat.zero_mul, Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at hspec
    omega
  let d' := depth i - 1
  have hreach : n - 2 ≤ (((i + p) % n) + d' * p) % n := by
    have hmod_eq : (((i + p) % n) + d' * p) % n = (i + (depth i) * p) % n := by
      rw [Nat.mod_add_mod]
      congr 1
      have hd_eq : depth i = 1 + d' := by omega
      rw [hd_eq, Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]
    rw [hmod_eq]
    exact hspec
  have hle_d' : depth ((i + p) % n) ≤ d' := Nat.find_min' (hhit ((i + p) % n)) hreach
  omega

/-- **Navarro–Ochoa–Prezza 4-Phrase Acyclic Fibonacci BMS (`nop21_fibWord_bms_le_four`):**
For every `k ≥ 5`, `bmsSize (fibWord k) ≤ 4` (`b(F_k) ≤ 4`, Navarro, Ochoa, & Prezza 2021,
`doi:10.1109/TIT.2020.3042746`). -/
theorem nop21_fibWord_bms_le_four {k : ℕ} (hk : 5 ≤ k) :
    bmsSize (fibWord k) ≤ 4 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 5 := ⟨k - 5, by omega⟩
  let A := fibWord (m + 4)
  let B := fibWord (m + 3)
  let T := fibWord (m + 5)
  have hT_eq : T = A ++ B := rfl
  let p := A.length
  let q := B.length
  let n := p + q
  have hp_ge : 3 ≤ p := length_fibWord_ge.2.2 (m + 4) (by omega)
  have hq_ge : 2 ≤ q := length_fibWord_ge.2.1 (m + 3) (by omega)
  have hT_len : T.length = n := by
    change (A ++ B).length = p + q
    exact List.length_append
  have hcop : Nat.Coprime p n := by
    have hc := coprime_length_fibWord (k := m + 3) (by omega)
    change Nat.Coprime p q at hc
    dsimp only [n]
    rwa [Nat.coprime_self_add_right]
  obtain ⟨depth, hdepth⟩ := exists_coprime_rotation_depth (p := p) (n := n) (by omega) hcop
  have hn2_lt : n - 2 < T.length := by omega
  have hn1_lt : n - 1 < T.length := by omega
  let ps : List (MacroPhrase Bool) :=
    [.copy p q, .copy 0 (p - 2), .lit T[n - 2], .lit T[n - 1]]
  have hvalid : ValidBMSAt T depth 0 ps := by
    -- Phrase 0: `copy p q` at `dst = 0` (`B <+: A <+: T` matches suffix `B` at `p`)
    refine ⟨by omega, by omega, by omega, fun t ht => ?_, ?_⟩
    · have hBA : B <+: A := fibWord_prefix_succ (by omega)
      have hqp : q ≤ p := hBA.length_le
      rcases hBA with ⟨rem, hA_split⟩
      have hleft : T[0 + t]? = B[t]? := by
        rw [Nat.zero_add, hT_eq, List.getElem?_append_left (by change t < p; omega), ← hA_split,
          List.getElem?_append_left ht]
      have hright : T[p + t]? = B[t]? := by
        rw [hT_eq, List.getElem?_append_right (Nat.le_add_right p t)]
        have hsub : p + t - A.length = t := by dsimp only [p]; omega
        rw [hsub]
      have hmod : (t + p) % n = p + t := by
        rw [Nat.add_comm t p]
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨by rw [Nat.zero_add] at hleft ⊢; exact hleft.trans hright.symm, ?_⟩
      have hdt := hdepth t (by omega)
      rw [hmod] at hdt
      rw [Nat.zero_add]
      exact hdt
    · -- Phrase 1: `copy 0 (p - 2)` at `dst = q` via Fine–Wilf `A ++ B` vs `B ++ A`
      rw [Nat.zero_add]
      refine ⟨by omega, by omega, by omega, fun t ht => ?_, ?_⟩
      · rcases fibWord_near_comm (k := m + 3) (by omega) with ⟨P, hAB, hBA⟩
        have hP_len : P.length = n - 2 := by
          have hl := congrArg List.length hAB
          change (A ++ B).length = (P ++ _).length at hl
          rw [List.length_append, List.length_append] at hl
          change p + q = P.length + _ at hl
          by_cases hev : (m + 3) % 2 = 0 <;> simp [hev] at hl <;> omega
        have hleft : T[q + t]? = P[q + t]? := by
          rw [hT_eq, hAB, List.getElem?_append_left (by omega)]
        have hright : T[0 + t]? = P[q + t]? := by
          rw [Nat.zero_add, hT_eq, List.getElem?_append_left (by change t < p; omega)]
          have hBA_t : (B ++ A)[q + t]? = A[t]? := by
            rw [List.getElem?_append_right (Nat.le_add_right q t)]
            have hsub : q + t - B.length = t := by dsimp only [q]; omega
            rw [hsub]
          rw [← hBA_t, hBA, List.getElem?_append_left (by omega)]
        have hmod : ((q + t) + p) % n = t := by
          have hsum : (q + t) + p = t + n := by dsimp only [n]; omega
          rw [hsum, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        refine ⟨hleft.trans hright.symm, ?_⟩
        have hdt := hdepth (q + t) (by omega)
        rw [hmod] at hdt
        rw [Nat.zero_add]
        exact hdt
      · -- Phrases 2 and 3: literal characters at `n - 2` and `n - 1`
        have hq_add : q + (p - 2) = n - 2 := by omega
        rw [hq_add]
        refine ⟨List.getElem?_eq_getElem hn2_lt, ?_⟩
        have hstep1 : n - 2 + 1 = n - 1 := by omega
        rw [hstep1]
        refine ⟨List.getElem?_eq_getElem hn1_lt, ?_⟩
        dsimp only [ValidBMSAt]
        omega
  calc bmsSize T ≤ ps.length := bmsSize_le_of_validBMS ⟨depth, hvalid⟩
    _ = 4 := rfl

/-- Explicit `(k - 1)`-phrase non-self-overlapping (hence self-overlapping) LZ77 parsing of
`fibWord k` (`k ≥ 3`): `[lit true, lit false]` on `F_3 = ab`, followed by appending
`copy 0 |F_{j-1}|` at each step `F_{j+1} = F_j ++ F_{j-1}`. -/
def fibLZ77Parsing : ℕ → List (MacroPhrase Bool)
  | 0 | 1 | 2 => []
  | 3 => [.lit true, .lit false]
  | k + 4 => fibLZ77Parsing (k + 3) ++ [.copy 0 (fibWord (k + 2)).length]

/-- Exact phrase count of `fibLZ77Parsing k` for `k ≥ 3`. -/
theorem length_fibLZ77Parsing : ∀ {k : ℕ}, 3 ≤ k → (fibLZ77Parsing k).length = k - 1
  | 3, _ => rfl
  | k + 4, _ => by
      have ih := length_fibLZ77Parsing (k := k + 3) (by omega)
      change (fibLZ77Parsing (k + 3) ++ [_]).length = k + 3
      rw [List.length_append, ih, List.length_singleton]
      omega

/-- Prefix extension of `ValidLZ77NoPartial` when extending the ambient target string `T` to
`T ++ suf`. -/
private theorem validLZ77NoPartial_extend_target {α : Type*} {T : List α} (suf : List α) :
    ∀ {d₀ d₁ : ℕ} {ps : List (MacroPhrase α)},
      d₁ ≤ T.length →
      ValidLZ77NoPartial T d₀ ps d₁ →
      ValidLZ77NoPartial (T ++ suf) d₀ ps d₁
  | _, _, [], _, h => h
  | d₀, _, .lit _ :: _, hd₁, ⟨hch, hrest⟩ => by
      have hlt : d₀ < T.length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hch; cases hch
      refine ⟨?_, validLZ77NoPartial_extend_target suf hd₁ hrest⟩
      rw [List.getElem?_append_left hlt]; exact hch
  | _, _, .copy _ _ :: _, hd₁, ⟨hl, hno, hd, hm, hrest⟩ => by
      refine ⟨hl, hno, by simp; omega, fun t ht => ?_,
        validLZ77NoPartial_extend_target suf hd₁ hrest⟩
      rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      exact hm t ht

/-- Concatenation of `ValidLZ77NoPartial` segments. -/
private theorem validLZ77NoPartial_append {α : Type*} {T : List α} :
    ∀ {d₀ d₁ d₂ : ℕ} {ps₁ ps₂ : List (MacroPhrase α)},
      ValidLZ77NoPartial T d₀ ps₁ d₁ →
      ValidLZ77NoPartial T d₁ ps₂ d₂ →
      ValidLZ77NoPartial T d₀ (ps₁ ++ ps₂) d₂
  | _, _, _, [], _, h1, h2 => by
      simp only [ValidLZ77NoPartial] at h1; subst h1; exact h2
  | _, _, _, .lit _ :: _, _, ⟨hch, hrest⟩, h2 =>
      ⟨hch, validLZ77NoPartial_append hrest h2⟩
  | _, _, _, .copy _ _ :: _, _, ⟨hl, hno, hd, hm, hrest⟩, h2 =>
      ⟨hl, hno, hd, hm, validLZ77NoPartial_append hrest h2⟩

/-- `fibLZ77Parsing k` is a valid non-self-overlapping LZ77 parsing of `fibWord k` (`k ≥ 3`). -/
theorem validLZ77No_fibLZ77Parsing : ∀ {k : ℕ}, 3 ≤ k → ValidLZ77No (fibWord k) (fibLZ77Parsing k)
  | 3, _ => ⟨rfl, ⟨rfl, rfl⟩⟩
  | k + 4, _ => by
      have ih := validLZ77No_fibLZ77Parsing (k := k + 3) (by omega)
      unfold ValidLZ77No at ih ⊢
      change ValidLZ77NoPartial (fibWord (k + 3) ++ fibWord (k + 2)) 0
        (fibLZ77Parsing (k + 3) ++ [.copy 0 (fibWord (k + 2)).length])
        (fibWord (k + 3) ++ fibWord (k + 2)).length
      have hext := validLZ77NoPartial_extend_target (fibWord (k + 2)) le_rfl ih
      apply validLZ77NoPartial_append hext
      have hpre : fibWord (k + 2) <+: fibWord (k + 3) := fibWord_prefix_succ (by omega)
      have hlen_le := hpre.length_le
      have hpos : 1 ≤ (fibWord (k + 2)).length := length_fibWord_ge.1 (k + 2) (by omega)
      refine ⟨hpos, by omega, by simp, fun t ht => ?_, ?_⟩
      · rcases hpre with ⟨rem, hsplit⟩
        rw [List.getElem?_append_right (Nat.le_add_right _ t), Nat.add_sub_cancel_left,
          Nat.zero_add, List.getElem?_append_left (by omega), ← hsplit,
          List.getElem?_append_left ht]
      · dsimp only [ValidLZ77NoPartial]
        simp

/-- Every nonempty `fibMorphWord X` starts with `true` (`(fibMorphWord X).head? ≠ some false`). -/
private theorem fibMorphWord_ne_false_cons :
    ∀ (X B : List Bool), fibMorphWord X ≠ false :: B
  | [], B, h => by simp [fibMorphWord] at h
  | true :: _, _, h => by simp [fibMorphWord, fibMorph] at h
  | false :: _, _, h => by simp [fibMorphWord, fibMorph] at h

/-- `fibMorphWord X` never contains two adjacent `false` symbols `[false, false]`. -/
private theorem fibMorphWord_no_false_false :
    ∀ (X A B : List Bool), fibMorphWord X ≠ A ++ (false :: false :: B)
  | [], A, B, h => by
      have hl := congrArg List.length h; simp [fibMorphWord] at hl
  | false :: xs, [], B, h => by
      simp [fibMorphWord, fibMorph] at h
  | false :: xs, c :: as, B, h => by
      change true :: fibMorphWord xs = c :: (as ++ (false :: false :: B)) at h
      exact fibMorphWord_no_false_false xs as B (List.cons.inj h).2
  | true :: xs, [], B, h => by
      simp [fibMorphWord, fibMorph] at h
  | true :: xs, [c], B, h => by
      change true :: false :: fibMorphWord xs = c :: false :: false :: B at h
      exact fibMorphWord_ne_false_cons xs B (List.cons.inj (List.cons.inj h).2).2
  | true :: xs, c₁ :: c₂ :: as, B, h => by
      change true :: false :: fibMorphWord xs = c₁ :: c₂ :: (as ++ (false :: false :: B)) at h
      exact fibMorphWord_no_false_false xs as B (List.cons.inj (List.cons.inj h).2).2

/-- Unique block-boundary splitting of `fibMorphWord X = A ++ B` whenever `B = []` or `B` begins
with `true`. -/
private theorem fibMorphWord_split_of_starts_true :
    ∀ (X A B : List Bool),
      fibMorphWord X = A ++ B →
      (B = [] ∨ B.head? = some true) →
      ∃ X₁ X₂, X = X₁ ++ X₂ ∧ A = fibMorphWord X₁ ∧ B = fibMorphWord X₂
  | [], A, B, h, _ => by
      simp only [fibMorphWord, List.flatMap_nil] at h
      have hA : A = [] := List.append_eq_nil_iff.mp h.symm |>.1
      have hB : B = [] := List.append_eq_nil_iff.mp h.symm |>.2
      exact ⟨[], [], rfl, hA, hB⟩
  | false :: xs, [], B, h, _ => ⟨[], false :: xs, rfl, rfl, h.symm⟩
  | false :: xs, a :: as, B, h, hB => by
      change true :: fibMorphWord xs = a :: (as ++ B) at h
      rcases List.cons.inj h with ⟨rfl, hrest⟩
      rcases fibMorphWord_split_of_starts_true xs as B hrest hB with ⟨X₁, X₂, rfl, rfl, rfl⟩
      exact ⟨false :: X₁, X₂, rfl, rfl, rfl⟩
  | true :: xs, [], B, h, _ => ⟨[], true :: xs, rfl, rfl, h.symm⟩
  | true :: xs, [a], B, h, hB => by
      change true :: false :: fibMorphWord xs = a :: B at h
      have hfalse_B : false :: fibMorphWord xs = B := (List.cons.inj h).2
      rw [← hfalse_B] at hB
      simp at hB
  | true :: xs, a₁ :: a₂ :: as, B, h, hB => by
      change true :: false :: fibMorphWord xs = a₁ :: a₂ :: (as ++ B) at h
      rcases List.cons.inj h with ⟨rfl, h2⟩
      rcases List.cons.inj h2 with ⟨rfl, hrest⟩
      rcases fibMorphWord_split_of_starts_true xs as B hrest hB with ⟨X₁, X₂, rfl, rfl, rfl⟩
      exact ⟨true :: X₁, X₂, rfl, rfl, rfl⟩

/-- Injectivity of the Fibonacci word morphism `fibMorphWord`. -/
private theorem fibMorphWord_injective :
    ∀ {X Y : List Bool}, fibMorphWord X = fibMorphWord Y → X = Y
  | [], [], _ => rfl
  | [], c :: _, h => by cases c <;> simp [fibMorphWord, fibMorph] at h
  | c :: _, [], h => by cases c <;> simp [fibMorphWord, fibMorph] at h
  | false :: xs, false :: ys, h => by
      change true :: fibMorphWord xs = true :: fibMorphWord ys at h
      exact congrArg (false :: ·) (fibMorphWord_injective (List.cons.inj h).2)
  | true :: xs, true :: ys, h => by
      change true :: false :: fibMorphWord xs = true :: false :: fibMorphWord ys at h
      exact congrArg (true :: ·) (fibMorphWord_injective (List.cons.inj (List.cons.inj h).2).2)
  | false :: xs, true :: ys, h => by
      change true :: fibMorphWord xs = true :: false :: fibMorphWord ys at h
      exact False.elim (fibMorphWord_ne_false_cons xs (fibMorphWord ys) (List.cons.inj h).2)
  | true :: xs, false :: ys, h => by
      change true :: false :: fibMorphWord xs = true :: fibMorphWord ys at h
      exact False.elim (fibMorphWord_ne_false_cons ys (fibMorphWord xs) (List.cons.inj h).2.symm)

/-- Wen–Wen singular factors `W_{m+4}` (`m : ℕ`) of the Fibonacci words:
`singularFib 0 = [true, true]` (`W_4`), `(true :: singularFib (2t + 1)) = fibMorphWord (singularFib (2t))`,
and `singularFib (2t + 2) = fibMorphWord (singularFib (2t + 1)) ++ [true]`. -/
def singularFib : ℕ → List Bool
  | 0 => [true, true]
  | m + 1 =>
      if m % 2 = 0 then (fibMorphWord (singularFib m)).tail
      else fibMorphWord (singularFib m) ++ [true]

/-- Exact head, last-element, and morphic equations for `singularFib m`. -/
private theorem singularFib_shape :
    ∀ (m : ℕ),
      (if m % 2 = 0 then
        (singularFib m).head? = some true ∧
        true :: singularFib (m + 1) = fibMorphWord (singularFib m)
      else
        (singularFib m).head? = some false ∧
        (∃ body, singularFib m = body ++ [false]) ∧
        singularFib (m + 1) = fibMorphWord (singularFib m) ++ [true])
  | 0 => by simp [singularFib, fibMorphWord, fibMorph]
  | m + 1 => by
      have ih := singularFib_shape m
      by_cases hev : m % 2 = 0
      · simp only [hev, ↓reduceIte] at ih
        have hodd : (m + 1) % 2 ≠ 0 := by omega
        simp only [hodd, ↓reduceIte]
        rcases ih with ⟨hhead, hcons⟩
        -- Since `(singularFib m).head? = some true`, `singularFib m = true :: tl`.
        cases hs : singularFib m with
        | nil => rw [hs] at hhead; simp at hhead
        | cons c tl =>
          rw [hs] at hhead hcons
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst hhead
          -- Also `singularFib m` (even `m`) ends with `true`, so `fibMorphWord (singularFib m)`
          -- ends with `[true, false]`, hence `singularFib (m + 1)` ends with `false`!
          have hend_true : ∃ pre0, true :: tl = pre0 ++ [true] := by
            cases m with
            | zero =>
              have h0 : true :: tl = [true, true] := hs.symm
              exact ⟨[true], h0⟩
            | succ m' =>
              have hodd' : m' % 2 ≠ 0 := by omega
              have hdef : singularFib (m' + 1) = fibMorphWord (singularFib m') ++ [true] := by
                simp [singularFib, hodd']
              exact ⟨fibMorphWord (singularFib m'), hs.symm.trans hdef⟩
          have hhead1 : (singularFib (m + 1)).head? = some false := by
            have h1 : true :: singularFib (m + 1) = true :: false :: fibMorphWord tl := by
              simpa [fibMorphWord, fibMorph] using hcons
            have h2 : singularFib (m + 1) = false :: fibMorphWord tl := (List.cons.inj h1).2
            simp [h2]
          have hbody : ∃ body, singularFib (m + 1) = body ++ [false] := by
            rcases hend_true with ⟨pre0, hpre0⟩
            have h1 : true :: singularFib (m + 1) = fibMorphWord pre0 ++ [true, false] := by
              rw [hcons, hpre0, fibMorphWord_append]
              rfl
            cases hp : fibMorphWord pre0 with
            | nil =>
              rw [hp, List.nil_append] at h1
              exact ⟨[], (List.cons.inj h1).2⟩
            | cons d ds =>
              have hrhs : (d :: ds) ++ [true, false] = d :: (ds ++ [true] ++ [false]) := by simp
              rw [hp, hrhs] at h1
              exact ⟨ds ++ [true], (List.cons.inj h1).2⟩
          exact ⟨hhead1, hbody, by simp [singularFib, hodd]⟩
      · simp only [hev, ↓reduceIte] at ih
        have hev1 : (m + 1) % 2 = 0 := by omega
        simp only [hev1, ↓reduceIte]
        rcases ih with ⟨hhead, _, hnext⟩
        have hhead1 : (singularFib (m + 1)).head? = some true := by
          rw [hnext]
          cases hs : fibMorphWord (singularFib m) with
          | nil => rfl
          | cons c cs =>
            cases c
            · exfalso; exact fibMorphWord_ne_false_cons (singularFib m) cs hs
            · rfl
        refine ⟨hhead1, ?_⟩
        have hdef : singularFib (m + 2) = (fibMorphWord (singularFib (m + 1))).tail := by
          simp [singularFib, hev1]
        rw [hdef]
        cases hfm : fibMorphWord (singularFib (m + 1)) with
        | nil =>
          exfalso
          rw [hnext, fibMorphWord_append] at hfm
          simp [fibMorphWord, fibMorph] at hfm
        | cons c cs =>
          cases c
          · exfalso; exact fibMorphWord_ne_false_cons (singularFib (m + 1)) cs hfm
          · rfl

/-- Canonical placement of `singularFib m` inside `fibWord (m + 5)` at exact offset
`(fibWord (m + 4)).length - 1` followed by a single trailing character. -/
theorem fibWord_eq_prefix_singularFib :
    ∀ (m : ℕ),
      ∃ P : List Bool,
        P.length + 1 = (fibWord (m + 4)).length ∧
        fibWord (m + 5) = P ++ singularFib m ++ [decide (m % 2 = 1)]
  | 0 => ⟨[true, false], rfl, rfl⟩
  | m + 1 => by
      rcases fibWord_eq_prefix_singularFib m with ⟨P, hPlen, hsplit⟩
      have hsh := singularFib_shape m
      by_cases hev : m % 2 = 0
      · simp only [hev, ↓reduceIte] at hsh
        rcases hsh with ⟨hhead, hcons⟩
        have hm1 : decide (m % 2 = 1) = false := decide_eq_false (by omega)
        have hm2 : decide ((m + 1) % 2 = 1) = true := decide_eq_true (by omega)
        rw [hm1] at hsplit
        have hF4 : fibWord (m + 4) = P ++ [true] := by
          have hpre := fibWord_prefix_succ (k := m + 4) (by omega)
          rcases hpre with ⟨rem, hrem⟩
          have htake := congrArg (List.take (P.length + 1)) (hrem.trans hsplit)
          rw [hPlen, List.take_left, ← hPlen] at htake
          cases hs : singularFib m with
          | nil => rw [hs] at hhead; simp at hhead
          | cons c tl =>
            rw [hs] at hhead htake
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            have hrhs : P ++ (true :: tl) ++ [false] = (P ++ [true]) ++ (tl ++ [false]) := by
              simp
            rw [hrhs, List.take_left' (by simp)] at htake
            exact htake
        refine ⟨fibMorphWord P ++ [true], ?_, ?_⟩
        · have hF5 := (fibMorphWord_fibWord (k := m + 4) (by omega)).symm
          rw [hF5, hF4, fibMorphWord_append]
          simp [fibMorphWord, fibMorph]
        · rw [← fibMorphWord_fibWord (k := m + 5) (by omega), hsplit,
            fibMorphWord_append, fibMorphWord_append, ← hcons, hm2]
          simp [fibMorphWord, fibMorph]
      · simp only [hev, ↓reduceIte] at hsh
        rcases hsh with ⟨hhead, _, hnext⟩
        have hm1 : decide (m % 2 = 1) = true := decide_eq_true (by omega)
        have hm2 : decide ((m + 1) % 2 = 1) = false := decide_eq_false (by omega)
        rw [hm1] at hsplit
        have hF4 : fibWord (m + 4) = P ++ [false] := by
          have hpre := fibWord_prefix_succ (k := m + 4) (by omega)
          rcases hpre with ⟨rem, hrem⟩
          have htake := congrArg (List.take (P.length + 1)) (hrem.trans hsplit)
          rw [hPlen, List.take_left, ← hPlen] at htake
          cases hs : singularFib m with
          | nil => rw [hs] at hhead; simp at hhead
          | cons c tl =>
            rw [hs] at hhead htake
            simp only [List.head?_cons, Option.some.injEq] at hhead
            subst hhead
            have hrhs : P ++ (false :: tl) ++ [true] = (P ++ [false]) ++ (tl ++ [true]) := by
              simp
            rw [hrhs, List.take_left' (by simp)] at htake
            exact htake
        refine ⟨fibMorphWord P, ?_, ?_⟩
        · have hF5 := (fibMorphWord_fibWord (k := m + 4) (by omega)).symm
          rw [hF5, hF4, fibMorphWord_append]
          simp [fibMorphWord, fibMorph]
        · rw [← fibMorphWord_fibWord (k := m + 5) (by omega), hsplit,
            fibMorphWord_append, fibMorphWord_append, hm2, hnext]
          simp [fibMorphWord, fibMorph]

/-- **Uniqueness of `singularFib m` inside `fibWord (m + 5)` (`singularFib_unique_in_fibWord`):**
Every occurrence `fibWord (m + 5) = pre ++ singularFib m ++ suf` aligns uniquely at
`pre.length + 1 = (fibWord (m + 4)).length`. -/
theorem singularFib_unique_in_fibWord :
    ∀ (m : ℕ) (pre suf : List Bool),
      fibWord (m + 5) = pre ++ singularFib m ++ suf →
      pre.length + 1 = (fibWord (m + 4)).length
  | 0, pre, suf, h => by
      simp only [Nat.zero_add] at h ⊢
      have hlen5 : (fibWord 5).length = 5 := rfl
      have hlen4 : (fibWord 4).length = 3 := rfl
      have hl0 : (singularFib 0).length = 2 := rfl
      have hlen : pre.length ≤ 3 := by
        have hl := congrArg List.length h
        rw [hlen5, List.length_append, List.length_append, hl0] at hl
        omega
      have hpre_eq : pre = (fibWord 5).take pre.length := by
        rw [h, List.append_assoc, List.take_left]
      have hcases : pre.length = 0 ∨ pre.length = 1 ∨ pre.length = 2 ∨ pre.length = 3 := by omega
      rcases hcases with hk | hk | hk | hk
      · rw [hk] at hpre_eq; subst hpre_eq; simp [fibWord, singularFib] at h
      · rw [hk] at hpre_eq; subst hpre_eq; simp [fibWord, singularFib] at h
      · omega
      · rw [hk] at hpre_eq; subst hpre_eq; simp [fibWord, singularFib] at h
  | m + 1, pre, suf, h => by
      rw [← fibMorphWord_fibWord (k := m + 5) (by omega)] at h
      have hsh := singularFib_shape m
      rcases fibWord_eq_prefix_singularFib m with ⟨P, hPlen, hPsplit⟩
      by_cases hev : m % 2 = 0
      · simp only [hev, ↓reduceIte] at hsh
        rcases hsh with ⟨hhead_m, hcons⟩
        have hsh1 := singularFib_shape (m + 1)
        have hodd1 : (m + 1) % 2 ≠ 0 := by omega
        simp only [hodd1, ↓reduceIte] at hsh1
        rcases hsh1 with ⟨hhead1, ⟨body, hbody⟩, _⟩
        cases hsing1 : singularFib (m + 1) with
        | nil => rw [hsing1] at hhead1; simp at hhead1
        | cons c₁ tl₁ =>
          rw [hsing1] at hhead1
          simp only [List.head?_cons, Option.some.injEq] at hhead1
          subst hhead1
          cases pre using List.reverseRecOn with
          | nil =>
            rw [hsing1, List.nil_append, List.cons_append] at h
            exact False.elim (fibMorphWord_ne_false_cons _ _ h)
          | append_singleton pre₀ last_c _ =>
            cases last_c
            · exfalso
              rw [hsing1] at h
              have hrhs : (pre₀ ++ [false]) ++ (false :: tl₁) ++ suf =
                  pre₀ ++ (false :: false :: (tl₁ ++ suf)) := by simp
              rw [hrhs] at h
              exact fibMorphWord_no_false_false _ _ _ h
            · have hrew : (pre₀ ++ [true]) ++ singularFib (m + 1) ++ suf =
                  pre₀ ++ ((true :: singularFib (m + 1)) ++ suf) := by simp
              rw [hrew, hcons] at h
              have hstart1 : (fibMorphWord (singularFib m) ++ suf) = [] ∨
                  (fibMorphWord (singularFib m) ++ suf).head? = some true := by
                rw [← hcons]; exact Or.inr rfl
              rcases fibMorphWord_split_of_starts_true (fibWord (m + 5)) pre₀
                  (fibMorphWord (singularFib m) ++ suf) h hstart1 with
                ⟨X₁, X_rest, hX_eq, hpre₀_eq, hrest_eq⟩
              have hsuf_true : suf = [] ∨ suf.head? = some true := by
                cases suf with
                | nil => exact Or.inl rfl
                | cons sc srest =>
                  cases sc
                  · exfalso
                    have hbad : fibMorphWord X_rest =
                        (true :: body) ++ (false :: false :: srest) := by
                      rw [← hrest_eq, ← hcons, hbody]
                      simp
                    exact fibMorphWord_no_false_false X_rest (true :: body) srest hbad
                  · exact Or.inr rfl
              rcases fibMorphWord_split_of_starts_true X_rest (fibMorphWord (singularFib m)) suf
                  hrest_eq.symm hsuf_true with
                ⟨X₂, X₃, hXr_eq, hX₂_fm, _⟩
              have hX₂_eq : X₂ = singularFib m := fibMorphWord_injective hX₂_fm.symm
              have hF5_occ : fibWord (m + 5) = X₁ ++ singularFib m ++ X₃ := by
                rw [hX_eq, hXr_eq, hX₂_eq, List.append_assoc]
              have hX₁_len := singularFib_unique_in_fibWord m X₁ X₃ hF5_occ
              have hX₁_eq_P : X₁ = P := by
                have ht1 : X₁ = (fibWord (m + 5)).take X₁.length := by
                  rw [hF5_occ, List.append_assoc, List.take_left]
                have ht2 : P = (fibWord (m + 5)).take P.length := by
                  rw [hPsplit, List.append_assoc, List.take_left]
                have hl_eq : X₁.length = P.length := by omega
                rw [ht1, hl_eq, ← ht2]
              have hF4_eq : fibWord (m + 4) = P ++ [true] := by
                have hpr := fibWord_prefix_succ (k := m + 4) (by omega)
                rcases hpr with ⟨rem, hrem⟩
                have htake := congrArg (List.take (P.length + 1)) (hrem.trans hPsplit)
                rw [hPlen, List.take_left, ← hPlen] at htake
                cases hs : singularFib m with
                | nil => rw [hs] at hhead_m; simp at hhead_m
                | cons cm tlm =>
                  rw [hs] at hhead_m htake
                  simp only [List.head?_cons, Option.some.injEq] at hhead_m
                  subst hhead_m
                  have hr : P ++ (true :: tlm) ++ [decide (m % 2 = 1)] =
                      (P ++ [true]) ++ (tlm ++ [decide (m % 2 = 1)]) := by simp
                  rw [hr, List.take_left' (by simp)] at htake
                  exact htake
              have hF5_len : (fibWord (m + 5)).length = (fibMorphWord P).length + 2 := by
                rw [← fibMorphWord_fibWord (k := m + 4) (by omega), hF4_eq, fibMorphWord_append]
                simp [fibMorphWord, fibMorph]
              rw [hpre₀_eq, hX₁_eq_P]
              simp [hF5_len]
      · -- Odd `m`: `singularFib (m + 1) = fibMorphWord (singularFib m) ++ [true]`.
        simp only [hev, ↓reduceIte] at hsh
        rcases hsh with ⟨hhead_m, _, hnext⟩
        rw [hnext] at h
        have hrew : pre ++ (fibMorphWord (singularFib m) ++ [true]) ++ suf =
            pre ++ (fibMorphWord (singularFib m) ++ (true :: suf)) := by simp
        rw [hrew] at h
        have hstart1 : (fibMorphWord (singularFib m) ++ (true :: suf)) = [] ∨
            (fibMorphWord (singularFib m) ++ (true :: suf)).head? = some true := by
          cases hfm : fibMorphWord (singularFib m) with
          | nil => exact Or.inr rfl
          | cons c cs =>
            cases c
            · exfalso; exact fibMorphWord_ne_false_cons (singularFib m) cs hfm
            · exact Or.inr rfl
        rcases fibMorphWord_split_of_starts_true (fibWord (m + 5)) pre
            (fibMorphWord (singularFib m) ++ (true :: suf)) h hstart1 with
          ⟨X₁, X_rest, hX_eq, hpre_eq, hrest_eq⟩
        rcases fibMorphWord_split_of_starts_true X_rest (fibMorphWord (singularFib m))
            (true :: suf) hrest_eq.symm (Or.inr rfl) with
          ⟨X₂, X₃, hXr_eq, hX₂_fm, _⟩
        have hX₂_eq : X₂ = singularFib m := fibMorphWord_injective hX₂_fm.symm
        have hF5_occ : fibWord (m + 5) = X₁ ++ singularFib m ++ X₃ := by
          rw [hX_eq, hXr_eq, hX₂_eq, List.append_assoc]
        have hX₁_len := singularFib_unique_in_fibWord m X₁ X₃ hF5_occ
        have hX₁_eq_P : X₁ = P := by
          have ht1 : X₁ = (fibWord (m + 5)).take X₁.length := by
            rw [hF5_occ, List.append_assoc, List.take_left]
          have ht2 : P = (fibWord (m + 5)).take P.length := by
            rw [hPsplit, List.append_assoc, List.take_left]
          have hl_eq : X₁.length = P.length := by omega
          rw [ht1, hl_eq, ← ht2]
        have hF4_eq : fibWord (m + 4) = P ++ [false] := by
          have hpr := fibWord_prefix_succ (k := m + 4) (by omega)
          rcases hpr with ⟨rem, hrem⟩
          have htake := congrArg (List.take (P.length + 1)) (hrem.trans hPsplit)
          rw [hPlen, List.take_left, ← hPlen] at htake
          cases hs : singularFib m with
          | nil => rw [hs] at hhead_m; simp at hhead_m
          | cons cm tlm =>
            rw [hs] at hhead_m htake
            simp only [List.head?_cons, Option.some.injEq] at hhead_m
            subst hhead_m
            have hr : P ++ (false :: tlm) ++ [decide (m % 2 = 1)] =
                (P ++ [false]) ++ (tlm ++ [decide (m % 2 = 1)]) := by simp
            rw [hr, List.take_left' (by simp)] at htake
            exact htake
        have hF5_len : (fibWord (m + 5)).length = (fibMorphWord P).length + 1 := by
          rw [← fibMorphWord_fibWord (k := m + 4) (by omega), hF4_eq, fibMorphWord_append]
          simp [fibMorphWord, fibMorph]
        rw [hpre_eq, hX₁_eq_P, hF5_len]

/-- Exact length of `singularFib m`: `(singularFib m).length = (fibWord (m + 3)).length`. -/
theorem length_singularFib (m : ℕ) :
    (singularFib m).length = (fibWord (m + 3)).length := by
  rcases fibWord_eq_prefix_singularFib m with ⟨P, hPlen, hsplit⟩
  have hl := congrArg List.length hsplit
  have hF5 : (fibWord (m + 5)).length = (fibWord (m + 4)).length + (fibWord (m + 3)).length :=
    length_fibWord_add_three (m + 2)
  simp only [List.length_append, List.length_singleton] at hl
  omega

/-- Single-phrase barrier on Fibonacci prefixes: if `fibWord (m + 5) <+: T` and a single
self-overlapping LZ77 phrase starts at `dst ≤ (fibWord (m + 4)).length - 1`, then its end position
is at most `(fibWord (m + 5)).length - 1`. -/
private theorem lz77Self_step_fibWord_barrier {T : List Bool} {m dst endPos : ℕ}
    (hpre : fibWord (m + 5) <+: T)
    (hdst : dst ≤ (fibWord (m + 4)).length - 1)
    {p : MacroPhrase Bool}
    (hp : ValidLZ77SelfPartial T dst [p] endPos) :
    endPos ≤ (fibWord (m + 5)).length - 1 := by
  have hF3_ge : 2 ≤ (fibWord (m + 3)).length := length_fibWord_ge.2.1 (m + 3) (by omega)
  have hF5_len : (fibWord (m + 5)).length =
      (fibWord (m + 4)).length + (fibWord (m + 3)).length :=
    length_fibWord_add_three (m + 2)
  cases p with
  | lit ch =>
    rcases hp with ⟨_, rfl⟩
    omega
  | copy src len =>
    rcases hp with ⟨_, hsrc_lt, hdst_T, hmatch, rfl⟩
    by_contra hreach
    -- `dst + len ≥ (fibWord (m + 5)).length`, so the copied interval covers `[|F_{m+4}| - 1 .. |F_{m+5}| - 2]`.
    rcases fibWord_eq_prefix_singularFib m with ⟨P, hPlen, hF5_split⟩
    let offset := P.length - dst
    let i' := src + offset
    have hi'_lt : i' < P.length := by dsimp only [i', offset]; omega
    let W := singularFib m
    have hW_len : W.length = (fibWord (m + 3)).length := length_singularFib m
    rcases hpre with ⟨T_rem, rfl⟩
    have hW_sub_P : subslice (fibWord (m + 5)) P.length W.length = W := by
      rw [hF5_split, List.append_assoc]
      unfold subslice
      rw [List.drop_left, List.take_left]
    have hW_sub_i' : subslice (fibWord (m + 5)) i' W.length = W := by
      conv_rhs => rw [← hW_sub_P]
      apply subslice_eq_of_forall_getElem? (by omega) (by omega)
      intro t ht
      have h1 : (fibWord (m + 5) ++ T_rem)[i' + t]? = (fibWord (m + 5))[i' + t]? :=
        List.getElem?_append_left (by omega)
      have h2 : (fibWord (m + 5) ++ T_rem)[P.length + t]? = (fibWord (m + 5))[P.length + t]? :=
        List.getElem?_append_left (by omega)
      have hm_step := hmatch (offset + t) (by dsimp only [offset]; omega)
      have hs1 : src + (offset + t) = i' + t := by dsimp only [i']; omega
      have hs2 : dst + (offset + t) = P.length + t := by dsimp only [offset]; omega
      rw [hs1, hs2, h1, h2] at hm_step
      exact hm_step.symm
    have hF5_re : fibWord (m + 5) =
        (fibWord (m + 5)).take i' ++ W ++ ((fibWord (m + 5)).drop i').drop W.length := by
      let L5 := fibWord (m + 5)
      have h1 : (L5.drop i').take W.length = W := hW_sub_i'
      calc L5
          = L5.take i' ++ L5.drop i' := (List.take_append_drop i' L5).symm
        _ = L5.take i' ++ ((L5.drop i').take W.length ++ (L5.drop i').drop W.length) :=
            congrArg (L5.take i' ++ ·) (List.take_append_drop W.length (L5.drop i')).symm
        _ = L5.take i' ++ (W ++ (L5.drop i').drop W.length) :=
            congrArg (fun X => L5.take i' ++ (X ++ (L5.drop i').drop W.length)) h1
        _ = L5.take i' ++ W ++ (L5.drop i').drop W.length :=
            (List.append_assoc _ _ _).symm
    have huniq := singularFib_unique_in_fibWord m
      ((fibWord (m + 5)).take i') (((fibWord (m + 5)).drop i').drop W.length) hF5_re
    rw [List.length_take, Nat.min_eq_left (by omega)] at huniq
    omega

/-- Multi-phrase prefix cap on Fibonacci words: for any `T` with `fibWord k <+: T` (`k ≥ 3`) and
any `s`-phrase self-overlapping LZ77 prefix (`1 ≤ s ≤ k - 2`) starting at `0`, the covered prefix
length satisfies `endPos ≤ (fibWord (s + 2)).length - 1`. -/
theorem lz77Self_prefix_bound_fibWord {T : List Bool} :
    ∀ (ps : List (MacroPhrase Bool)) {endPos k : ℕ},
      1 ≤ ps.length →
      ps.length + 2 ≤ k →
      fibWord k <+: T →
      ValidLZ77SelfPartial T 0 ps endPos →
      endPos ≤ (fibWord (ps.length + 2)).length - 1 := by
  intro ps
  induction ps using List.reverseRecOn with
  | nil =>
    intro _ _ h1; simp at h1
  | append_singleton init last ih =>
    intro endPos k _ hlen_k hpre hval
    -- Split `ValidLZ77SelfPartial T 0 (init ++ [last]) endPos` at intermediate offset `mid`!
    have hsplit_partial : ∀ {d₀ d₂ : ℕ} (xs : List (MacroPhrase Bool)) (p : MacroPhrase Bool),
        ValidLZ77SelfPartial T d₀ (xs ++ [p]) d₂ →
        ∃ d₁, ValidLZ77SelfPartial T d₀ xs d₁ ∧ ValidLZ77SelfPartial T d₁ [p] d₂ := by
      intro d₀ d₂ xs p hv
      induction xs generalizing d₀ with
      | nil => exact ⟨d₀, rfl, hv⟩
      | cons q qs ihq =>
        cases q with
        | lit ch =>
          rcases ihq hv.2 with ⟨d₁, h1, h2⟩
          exact ⟨d₁, ⟨hv.1, h1⟩, h2⟩
        | copy src len =>
          rcases hv with ⟨hl, hs, hd, hm, hrest⟩
          rcases ihq hrest with ⟨d₁, h1, h2⟩
          exact ⟨d₁, ⟨hl, hs, hd, hm, h1⟩, h2⟩
    rcases hsplit_partial init last hval with ⟨mid, hinit_val, hlast_val⟩
    cases hinit_len : init.length with
    | zero =>
      have hinit_nil : init = [] := List.eq_nil_of_length_eq_zero hinit_len
      subst hinit_nil
      simp only [ValidLZ77SelfPartial] at hinit_val
      subst hinit_val
      cases last with
      | lit _ =>
        rcases hlast_val with ⟨_, rfl⟩
        rfl
      | copy _ _ =>
        rcases hlast_val with ⟨_, hlt, _, _, _⟩; omega
    | succ s =>
      by_cases hs0 : s = 0
      · -- `init.length = 1`, so `ps.length = 2`, bounding `endPos ≤ |F_4| - 1 = 2`.
        have hlen1 : init.length = 1 := by omega
        have hmid_le : mid ≤ 1 := by
          have hb := ih (k := k) (by omega) (by omega) hpre hinit_val
          rw [hlen1] at hb
          exact hb
        have hpre3 : fibWord 3 <+: T :=
          (fibWord_prefix_of_le (by decide) (by omega : 3 ≤ k)).trans hpre
        rcases hpre3 with ⟨rem3, rfl⟩
        cases last with
        | lit _ =>
          rcases hlast_val with ⟨_, rfl⟩
          simp only [List.length_append, List.length_singleton, hlen1]
          change mid + 1 ≤ 3 - 1
          omega
        | copy src len =>
          rcases hlast_val with ⟨_, hsrc_lt, _, hmatch, rfl⟩
          -- `src < mid ≤ 1` forces `src = 0`, `mid = 1`, where `T[0] = true ≠ false = T[1]`.
          have hmid1 : mid = 1 := by omega
          have hsrc0 : src = 0 := by omega
          subst hmid1 hsrc0
          have hm0 := hmatch 0 (by omega)
          simp [fibWord] at hm0
      · -- `init.length = s + 1 ≥ 2`: apply `lz77Self_step_fibWord_barrier` with `m = s - 1`!
        have hs1 : 1 ≤ s := by omega
        have hmid_le : mid ≤ (fibWord ((s - 1) + 4)).length - 1 := by
          have hb := ih (k := k) (by omega) (by simp [List.length_append, hinit_len] at hlen_k; omega)
            hpre hinit_val
          have heq_idx : init.length + 2 = (s - 1) + 4 := by omega
          rwa [heq_idx] at hb
        have hpre_m : fibWord ((s - 1) + 5) <+: T :=
          (fibWord_prefix_of_le (by omega)
            (by simp [List.length_append, hinit_len] at hlen_k; omega)).trans hpre
        have hbar := lz77Self_step_fibWord_barrier hpre_m hmid_le hlast_val
        have heq_out : (init ++ [last]).length + 2 = (s - 1) + 5 := by
          simp [List.length_append, hinit_len]; omega
        rwa [heq_out]

/-- **Exact Self-Overlapping and Non-Self-Overlapping LZ77 Size of Fibonacci Words
(`nop21_fibWord_lz77Self_eq`):**
For every `k ≥ 3`, `lz77SelfSize (fibWord k) = k - 1` and `lz77NoSize (fibWord k) = k - 1`. -/
theorem nop21_fibWord_lz77Self_eq {k : ℕ} (hk : 3 ≤ k) :
    lz77SelfSize (fibWord k) = k - 1 ∧ lz77NoSize (fibWord k) = k - 1 := by
  have hup_no : lz77NoSize (fibWord k) ≤ k - 1 := by
    rw [← length_fibLZ77Parsing hk]
    exact lz77NoSize_le_of_valid (validLZ77No_fibLZ77Parsing hk)
  have hup_self : lz77SelfSize (fibWord k) ≤ k - 1 :=
    (lz77Self_le_lz77No (fibWord k)).trans hup_no
  have hlow_self : k - 1 ≤ lz77SelfSize (fibWord k) := by
    obtain ⟨ps, hv, hlen⟩ := exists_validLZ77Self_length_eq (fibWord k)
    rw [← hlen]
    have hk_pos : 2 ≤ (fibWord k).length := length_fibWord_ge.2.1 k hk
    by_contra hlt
    cases hps : ps.length with
    | zero =>
      have hnil : ps = [] := List.eq_nil_of_length_eq_zero hps
      subst hnil
      simp only [ValidLZ77Self, ValidLZ77SelfPartial] at hv
      omega
    | succ r =>
      have hbound := lz77Self_prefix_bound_fibWord ps (k := k) (by omega) (by omega)
        List.prefix_rfl hv
      have hmono : (fibWord (ps.length + 2)).length ≤ (fibWord k).length :=
        (fibWord_prefix_of_le (by omega) (by omega)).length_le
      omega
  exact ⟨le_antisymm hup_self hlow_self,
    le_antisymm hup_no (hlow_self.trans (lz77Self_le_lz77No (fibWord k)))⟩

/-- **Navarro–Ochoa–Prezza Logarithmic Separation `z_self(F_k) / b(F_k) = Ω(log |F_k|)`
(`nop21_fibonacci_z_over_b_log_separation`):**
For every `k ≥ 5`, the Fibonacci word `fibWord k` satisfies `1 ≤ bmsSize (fibWord k) ≤ 4`,
`lz77SelfSize (fibWord k) = k - 1`, `2 ^ ((k - 2) / 2) ≤ (fibWord k).length`, and
`((k - 1 : ℕ) : ℚ) / 4 ≤ (lz77SelfSize (fibWord k) : ℚ) / (bmsSize (fibWord k) : ℚ)`. -/
theorem nop21_fibonacci_z_over_b_log_separation {k : ℕ} (hk : 5 ≤ k) :
    1 ≤ bmsSize (fibWord k) ∧
    bmsSize (fibWord k) ≤ 4 ∧
    lz77SelfSize (fibWord k) = k - 1 ∧
    2 ^ ((k - 2) / 2) ≤ (fibWord k).length ∧
    ((k - 1 : ℕ) : ℚ) / 4 ≤ (lz77SelfSize (fibWord k) : ℚ) / (bmsSize (fibWord k) : ℚ) := by
  have hne : fibWord k ≠ [] := by
    have hl := length_fibWord_ge.1 k (by omega)
    exact List.length_pos_iff.mp (by omega)
  have hb1 : 1 ≤ bmsSize (fibWord k) :=
    (one_le_minAttractorSize_of_ne_nil hne).trans (kp18_gamma_le_b (fibWord k))
  have hb4 : bmsSize (fibWord k) ≤ 4 := nop21_fibWord_bms_le_four hk
  have hz : lz77SelfSize (fibWord k) = k - 1 := (nop21_fibWord_lz77Self_eq (by omega)).1
  have hpow : 2 ^ ((k - 2) / 2) ≤ (fibWord k).length := by
    let m := (k - 2) / 2
    have hle_k : 2 * m + 2 ≤ k := by dsimp only [m]; omega
    exact (two_pow_le_length_fibWord m).trans
      (fibWord_prefix_of_le (by omega) hle_k).length_le
  have hratio :
      ((k - 1 : ℕ) : ℚ) / 4 ≤ (lz77SelfSize (fibWord k) : ℚ) / (bmsSize (fibWord k) : ℚ) := by
    rw [hz]
    have hb_pos : (0 : ℚ) < (bmsSize (fibWord k) : ℚ) := by exact_mod_cast hb1
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 4) hb_pos]
    have hb4_q : (bmsSize (fibWord k) : ℚ) ≤ 4 := by exact_mod_cast hb4
    have hk_nonneg : (0 : ℚ) ≤ ((k - 1 : ℕ) : ℚ) := Nat.cast_nonneg _
    nlinarith
  exact ⟨hb1, hb4, hz, hpow, hratio⟩

/-! ## Section 6: Storer–Szymanski Macro-Scheme Expansion Algebra and Sentinel Utilities -/

/-- A macro-scheme symbol: either an alphabet literal `Sum.inl a` or a pointer `Sum.inr p`. -/
abbrev MacroSymbol := ℕ ⊕ ℕ

/-- `IsOver k m u` holds when every literal in `u` is `< k` and every pointer index is `< m`. -/
def IsOver (k m : ℕ) (u : List MacroSymbol) : Prop :=
  ∀ c ∈ u, Sum.elim (· < k) (· < m) c

/-- Number of pointer occurrences (`Sum.inr _`) in a macro string `u`. -/
def pointerCount (u : List MacroSymbol) : ℕ := u.countP Sum.isRight

/-- Single pointer-replacement step: one occurrence of `Sum.inr p` is replaced by `σ p`. -/
def ReplaceStep (σ : ℕ → List MacroSymbol) (u v : List MacroSymbol) : Prop :=
  ∃ x y : List MacroSymbol, ∃ p : ℕ, u = x ++ Sum.inr p :: y ∧ v = x ++ σ p ++ y

/-- Per-symbol macro cost at pointer cost `h`: literals cost `1` and pointers cost `h`. -/
def symCost (h : ℕ) : MacroSymbol → ℕ
  | Sum.inl _ => 1
  | Sum.inr _ => h

/-- Total additive macro cost of a symbol list `u` at pointer cost `h`. -/
def wordCost (h : ℕ) (u : List MacroSymbol) : ℕ :=
  (u.map (symCost h)).sum

/-- `wordCost` is additive under list concatenation. -/
theorem wordCost_append (h : ℕ) (u v : List MacroSymbol) :
    wordCost h (u ++ v) = wordCost h u + wordCost h v := by
  simp [wordCost, List.map_append, List.sum_append]

/-- `wordCost` on a literal list `t.map Sum.inl` equals `t.length`. -/
theorem wordCost_map_inl (h : ℕ) (t : List ℕ) :
    wordCost h (t.map Sum.inl) = t.length := by
  induction t with
  | nil => simp [wordCost]
  | cons a t ih => simp [wordCost, symCost] at ih ⊢; omega

/-- For any positive pointer cost `1 ≤ h`, `wordCost h u = u.length + (h - 1) * pointerCount u`. -/
theorem wordCost_eq_length_add {h : ℕ} (hh : 1 ≤ h) (u : List MacroSymbol) :
    wordCost h u = u.length + (h - 1) * pointerCount u := by
  induction u with
  | nil => simp [wordCost, pointerCount]
  | cons c u ih =>
    cases c with
    | inl a =>
      simp only [wordCost, List.map_cons, List.sum_cons, symCost, List.length_cons,
        pointerCount, List.countP_cons, Sum.isRight_inl, Bool.false_eq_true, ↓reduceIte,
        Nat.add_zero] at ih ⊢
      omega
    | inr p =>
      simp only [wordCost, List.map_cons, List.sum_cons, symCost, List.length_cons,
        pointerCount, List.countP_cons, Sum.isRight_inr, ↓reduceIte] at ih ⊢
      have h1 : (h - 1) * (u.countP Sum.isRight + 1) = (h - 1) * u.countP Sum.isRight + (h - 1) := by
        ring
      omega

/-- Structural big-step macro derivation `DerivesIn σ u t k`: `u` expands via `σ` to terminal
string `t` in exactly `k` pointer replacements. -/
inductive DerivesIn (σ : ℕ → List MacroSymbol) : List MacroSymbol → List ℕ → ℕ → Prop
  | nil : DerivesIn σ [] [] 0
  | inl {a : ℕ} {u : List MacroSymbol} {t : List ℕ} {k : ℕ} :
      DerivesIn σ u t k → DerivesIn σ (Sum.inl a :: u) (a :: t) k
  | inr {p : ℕ} {u : List MacroSymbol} {tp tu : List ℕ} {kp ku : ℕ} :
      DerivesIn σ (σ p) tp kp → DerivesIn σ u tu ku →
      DerivesIn σ (Sum.inr p :: u) (tp ++ tu) (kp + 1 + ku)

/-- Any pure literal list `t.map Sum.inl` derives `t` in `0` steps. -/
theorem derivesIn_map_inl (σ : ℕ → List MacroSymbol) (t : List ℕ) :
    DerivesIn σ (t.map Sum.inl) t 0 := by
  induction t with
  | nil => exact DerivesIn.nil
  | cons a t ih => exact DerivesIn.inl ih

/-- Concatenation of two `DerivesIn` derivations adds their step counts. -/
theorem derivesIn_append {σ : ℕ → List MacroSymbol} {u v : List MacroSymbol} {tu tv : List ℕ}
    {ku kv : ℕ} (hu : DerivesIn σ u tu ku) (hv : DerivesIn σ v tv kv) :
    DerivesIn σ (u ++ v) (tu ++ tv) (ku + kv) := by
  induction hu with
  | nil => simpa using hv
  | inl _ ih =>
    simpa [List.cons_append] using DerivesIn.inl ih
  | @inr p u' tp tu' kp ku' hp _ _ ihu =>
    have heq : kp + 1 + ku' + kv = kp + 1 + (ku' + kv) := by omega
    rw [heq, List.cons_append, List.append_assoc]
    exact DerivesIn.inr hp ihu

/-- Splitting a `DerivesIn` derivation across `u ++ v` splits both output and step count. -/
theorem derivesIn_split {σ : ℕ → List MacroSymbol} :
    ∀ {u v : List MacroSymbol} {t : List ℕ} {k : ℕ},
      DerivesIn σ (u ++ v) t k →
      ∃ tu tv ku kv, t = tu ++ tv ∧ k = ku + kv ∧ DerivesIn σ u tu ku ∧ DerivesIn σ v tv kv
  | [], v, t, k, h => ⟨[], t, 0, k, by simp, by omega, DerivesIn.nil, h⟩
  | Sum.inl a :: u, v, t, k, h => by
    cases h with
    | inl hrest =>
      rcases derivesIn_split hrest with ⟨tu, tv, ku, kv, rfl, rfl, hu, hv⟩
      exact ⟨a :: tu, tv, ku, kv, rfl, rfl, DerivesIn.inl hu, hv⟩
  | Sum.inr p :: u, v, t, k, h => by
    cases h with
    | inr hp hrest =>
      rcases derivesIn_split hrest with ⟨tu, tv, ku, kv, rfl, rfl, hu, hv⟩
      exact ⟨_ ++ tu, tv, _ + 1 + ku, kv, by simp [List.append_assoc], by omega,
        DerivesIn.inr hp hu, hv⟩

/-- Determinism of `DerivesIn`: both the terminal yield `t` and step count `k` are uniquely
determined by `σ` and `u`. -/
theorem derivesIn_unique {σ : ℕ → List MacroSymbol} {u : List MacroSymbol} {t₁ t₂ : List ℕ}
    {k₁ k₂ : ℕ} (h₁ : DerivesIn σ u t₁ k₁) (h₂ : DerivesIn σ u t₂ k₂) :
    t₁ = t₂ ∧ k₁ = k₂ := by
  induction h₁ generalizing t₂ k₂ with
  | nil =>
    cases h₂
    exact ⟨rfl, rfl⟩
  | inl _ ih =>
    cases h₂ with
    | inl h₂' =>
      rcases ih h₂' with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩
  | inr hp hu ihp ihu =>
    cases h₂ with
    | inr hp' hu' =>
      rcases ihp hp' with ⟨rfl, rfl⟩
      rcases ihu hu' with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

/-- Prepending a single `ReplaceStep` increments the `DerivesIn` step count by `1`. -/
theorem derivesIn_of_replaceStep {σ : ℕ → List MacroSymbol} {u v : List MacroSymbol} {t : List ℕ}
    {k : ℕ} (hstep : ReplaceStep σ u v) (hv : DerivesIn σ v t k) :
    DerivesIn σ u t (k + 1) := by
  rcases hstep with ⟨x, y, p, rfl, rfl⟩
  rw [List.append_assoc] at hv
  rcases derivesIn_split hv with ⟨tx, tpy, kx, kpy, rfl, rfl, hx, hpy⟩
  rcases derivesIn_split hpy with ⟨tp, ty, kp, ky, rfl, rfl, hp, hy⟩
  have hk : kx + (kp + ky) + 1 = kx + (kp + 1 + ky) := by omega
  rw [hk]
  exact derivesIn_append hx (DerivesIn.inr hp hy)

/-- Lifting `ReplaceStep` to list contexts on the left and right. -/
theorem replaceStep_context {σ : ℕ → List MacroSymbol} (x y : List MacroSymbol)
    {u v : List MacroSymbol} (h : ReplaceStep σ u v) :
    ReplaceStep σ (x ++ u ++ y) (x ++ v ++ y) := by
  rcases h with ⟨x', y', p, rfl, rfl⟩
  refine ⟨x ++ x', y' ++ y, p, ?_, ?_⟩ <;> simp [List.append_assoc]

/-- Lifting `Relation.ReflTransGen (ReplaceStep σ)` to list contexts. -/
theorem reflTransGen_replaceStep_context {σ : ℕ → List MacroSymbol} (x y : List MacroSymbol)
    {u v : List MacroSymbol} (h : Relation.ReflTransGen (ReplaceStep σ) u v) :
    Relation.ReflTransGen (ReplaceStep σ) (x ++ u ++ y) (x ++ v ++ y) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hstep ih =>
    exact Relation.ReflTransGen.tail ih (replaceStep_context x y hstep)

/-- Soundness of `DerivesIn`: every `DerivesIn σ u t k` induces a multi-step `ReplaceStep`
reduction from `u` to `t.map Sum.inl`. -/
theorem derivesIn_to_reflTransGen {σ : ℕ → List MacroSymbol} {u : List MacroSymbol} {t : List ℕ}
    {k : ℕ} (h : DerivesIn σ u t k) :
    Relation.ReflTransGen (ReplaceStep σ) u (t.map Sum.inl) := by
  induction h with
  | nil => exact Relation.ReflTransGen.refl
  | @inl a u' t' _ _ ih =>
    simpa using reflTransGen_replaceStep_context [Sum.inl a] [] ih
  | @inr p u' tp tu _ _ _ _ ihp ihu =>
    have h1 : ReplaceStep σ (Sum.inr p :: u') (σ p ++ u') := ⟨[], u', p, rfl, rfl⟩
    have h2 : Relation.ReflTransGen (ReplaceStep σ) (σ p ++ u') (tp.map Sum.inl ++ u') := by
      simpa using reflTransGen_replaceStep_context [] u' ihp
    have h3 : Relation.ReflTransGen (ReplaceStep σ) (tp.map Sum.inl ++ u')
        (tp.map Sum.inl ++ tu.map Sum.inl) := by
      simpa using reflTransGen_replaceStep_context (tp.map Sum.inl) [] ihu
    simpa [List.map_append] using (Relation.ReflTransGen.head h1 (h2.trans h3))

/-- Exact equivalence between `Relation.ReflTransGen (ReplaceStep σ)` and big-step `DerivesIn`. -/
theorem reflTransGen_replaceStep_iff_derivesIn {σ : ℕ → List MacroSymbol} {u : List MacroSymbol}
    {t : List ℕ} :
    Relation.ReflTransGen (ReplaceStep σ) u (t.map Sum.inl) ↔ ∃ k, DerivesIn σ u t k := by
  constructor
  · intro h
    suffices ∀ v, Relation.ReflTransGen (ReplaceStep σ) u v →
        ∀ k, DerivesIn σ v t k → ∃ k', DerivesIn σ u t k' from
      this (t.map Sum.inl) h 0 (derivesIn_map_inl σ t)
    intro v huv
    induction huv with
    | refl => intro k hk; exact ⟨k, hk⟩
    | tail _ hstep ih =>
      intro k hk
      exact ih (k + 1) (derivesIn_of_replaceStep hstep hk)
  · rintro ⟨_, h⟩
    exact derivesIn_to_reflTransGen h

/-- Every pointer `Sum.inr p ∈ u` in a derivation `DerivesIn σ u t k` has a sub-derivation of `σ p`
with strictly fewer steps `kp < k` whose terminal yield is an infix of `t`. -/
theorem derivesIn_ptr_mem {σ : ℕ → List MacroSymbol} {u : List MacroSymbol} {t : List ℕ} {k : ℕ}
    (h : DerivesIn σ u t k) {p : ℕ} (hp : Sum.inr p ∈ u) :
    ∃ tp kp, kp < k ∧ DerivesIn σ (σ p) tp kp ∧ tp <:+: t := by
  induction h with
  | nil => cases hp
  | inl _ ih =>
    rcases List.mem_cons.mp hp with hEq | hmem
    · cases hEq
    · rcases ih hmem with ⟨tp, kp, hlt, hd, hinf⟩
      exact ⟨tp, kp, hlt, hd, List.infix_cons hinf⟩
  | @inr q u' tq tu kq ku hq hu _ ihu =>
    rcases List.mem_cons.mp hp with hEq | hmem
    · cases hEq
      exact ⟨tq, kq, by omega, hq, List.infix_append_left⟩
    · rcases ihu hmem with ⟨tp, kp, hlt, hd, hinf⟩
      exact ⟨tp, kp, by omega, hd, hinf.trans List.infix_append_right⟩

/-- Every literal `Sum.inl a ∈ u` in `DerivesIn σ u t k` appears in the terminal string `t`. -/
theorem derivesIn_inl_mem {σ : ℕ → List MacroSymbol} {u : List MacroSymbol} {t : List ℕ} {k : ℕ}
    (h : DerivesIn σ u t k) {a : ℕ} (ha : Sum.inl a ∈ u) : a ∈ t := by
  induction h with
  | nil => cases ha
  | inl _ ih =>
    rcases List.mem_cons.mp ha with hEq | hmem
    · cases hEq; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hmem)
  | inr _ _ _ ihu =>
    rcases List.mem_cons.mp ha with hEq | hmem
    · cases hEq
    · exact List.mem_append_right _ (ihu hmem)

/-- Pointer-flattening operator `flattenSmall τ h`: replaces every pointer `Sum.inr p` whose
terminal expansion `τ p` has length `≤ h` by its explicit literal expansion `(τ p).map Sum.inl`. -/
def flattenSmall (τ : ℕ → List ℕ) (h : ℕ) (u : List MacroSymbol) : List MacroSymbol :=
  u.flatMap fun c =>
    match c with
    | Sum.inl a => [Sum.inl a]
    | Sum.inr p => if (τ p).length ≤ h then (τ p).map Sum.inl else [Sum.inr p]

/-- `flattenSmall` never increases `wordCost h`. -/
theorem wordCost_flattenSmall_le (τ : ℕ → List ℕ) (h : ℕ) (u : List MacroSymbol) :
    wordCost h (flattenSmall τ h u) ≤ wordCost h u := by
  induction u with
  | nil => simp [flattenSmall, wordCost]
  | cons c u ih =>
    cases c with
    | inl a =>
      simp only [flattenSmall, List.flatMap_cons, List.singleton_append, wordCost,
        List.map_cons, List.sum_cons, symCost] at ih ⊢
      omega
    | inr p =>
      change wordCost h ((if (τ p).length ≤ h then (τ p).map Sum.inl else [Sum.inr p]) ++
        flattenSmall τ h u) ≤ wordCost h (Sum.inr p :: u)
      rw [wordCost_append]
      have htail : wordCost h (Sum.inr p :: u) = h + wordCost h u := by
        simp [wordCost, symCost]
      rw [htail]
      split_ifs with hle
      · rw [wordCost_map_inl]; omega
      · have hs : wordCost h [Sum.inr p] = h := by simp [wordCost, symCost]
        rw [hs]; omega

/-- `flattenSmall` preserves list infixes (`List.IsInfix`). -/
theorem isInfix_flattenSmall (τ : ℕ → List ℕ) (h : ℕ) {u v : List MacroSymbol} (hinf : u <:+: v) :
    flattenSmall τ h u <:+: flattenSmall τ h v := by
  rcases hinf with ⟨x, y, rfl⟩
  refine ⟨flattenSmall τ h x, flattenSmall τ h y, ?_⟩
  simp [flattenSmall, List.flatMap_append]

/-- Every pointer remaining in `flattenSmall τ h u` satisfies `h < (τ p).length`. -/
theorem gt_of_mem_flattenSmall {τ : ℕ → List ℕ} {h : ℕ} {u : List MacroSymbol} {p : ℕ}
    (hp : Sum.inr p ∈ flattenSmall τ h u) : h < (τ p).length := by
  rcases List.mem_flatMap.mp hp with ⟨c, _, hc⟩
  cases c with
  | inl a => simp at hc
  | inr q =>
    dsimp only at hc
    split_ifs at hc with hle
    · rcases List.mem_map.mp hc with ⟨_, _, hEq⟩
      cases hEq
    · simp only [List.mem_singleton, Sum.inr.injEq] at hc
      subst hc
      omega

/-- `flattenSmall` preserves `DerivesIn` whenever `τ` agrees with the unique expansion of every
deriving pointer under `σ`. -/
theorem derivesIn_flattenSmall {σ : ℕ → List MacroSymbol} {τ : ℕ → List ℕ} (h : ℕ)
    (hτ : ∀ p tp kp, DerivesIn σ (σ p) tp kp → τ p = tp)
    {u : List MacroSymbol} {t : List ℕ} {k : ℕ} (hder : DerivesIn σ u t k) :
    ∃ k', k' ≤ k ∧
      DerivesIn (fun p => flattenSmall τ h (σ p)) (flattenSmall τ h u) t k' := by
  induction hder with
  | nil => exact ⟨0, le_refl 0, DerivesIn.nil⟩
  | inl _ ih =>
    rcases ih with ⟨k', hle, hd⟩
    exact ⟨k', hle, DerivesIn.inl hd⟩
  | @inr p u' tp tu kp ku hp hu ihp ihu =>
    rcases ihp with ⟨kp', hkp', hdp'⟩
    rcases ihu with ⟨ku', hku', hdu'⟩
    have hτp : τ p = tp := hτ p tp kp hp
    by_cases hlen : (τ p).length ≤ h
    · refine ⟨ku', by omega, ?_⟩
      change DerivesIn _ ((if (τ p).length ≤ h then (τ p).map Sum.inl else [Sum.inr p]) ++
        flattenSmall τ h u') _ _
      simp only [hlen, ↓reduceIte]
      rw [hτp]
      have h0 := derivesIn_append (derivesIn_map_inl (fun q => flattenSmall τ h (σ q)) tp) hdu'
      simpa only [Nat.zero_add] using h0
    · refine ⟨kp' + 1 + ku', by omega, ?_⟩
      change DerivesIn _ ((if (τ p).length ≤ h then (τ p).map Sum.inl else [Sum.inr p]) ++
        flattenSmall τ h u') _ _
      simp only [hlen, ↓reduceIte, List.singleton_append]
      exact DerivesIn.inr hdp' hdu'

/-- **Literal Triple Extraction Lemma (`literal_triple_in_D`):**
Suppose every active pointer under `σ` expands to a terminal string of length `≥ 3`, and every
pointer `< m` is defined as an infix of `D`. If some active pointer `p₀ < m` expands to a length-3
string `w`, then the pure literal word `w.map Sum.inl` occurs verbatim as an infix of `D`. -/
theorem literal_triple_in_D {k m : ℕ} {D : List MacroSymbol} {σ : ℕ → List MacroSymbol}
    (hD : IsOver k m D) (hσ : ∀ p < m, σ p <:+: D)
    (hlen3 : ∀ p < m, ∀ tp kp, DerivesIn σ (σ p) tp kp → 3 ≤ tp.length)
    {w : List ℕ} (hw : w.length = 3)
    (hex : ∃ p₀ < m, ∃ k₀, DerivesIn σ (σ p₀) w k₀) :
    w.map Sum.inl <:+: D := by
  classical
  let P : ℕ → Prop := fun steps => ∃ p < m, DerivesIn σ (σ p) w steps
  have hPex : ∃ steps, P steps := by
    rcases hex with ⟨p₀, hp₀, k₀, hder⟩
    exact ⟨k₀, p₀, hp₀, hder⟩
  let minK := Nat.find hPex
  have hminSpec : P minK := Nat.find_spec hPex
  rcases hminSpec with ⟨p, hp, hdp⟩
  have hnoPtr : ∀ q, Sum.inr q ∉ σ p := by
    intro q hq
    have hqlt : q < m := hD (Sum.inr q) ((hσ p hp).subset hq)
    rcases derivesIn_ptr_mem hdp hq with ⟨tq, kq, hlt, hdq, hinf⟩
    have hge3 : 3 ≤ tq.length := hlen3 q hqlt tq kq hdq
    rcases hinf with ⟨x, y, hxy⟩
    have hle3 : tq.length ≤ 3 := by
      have := congrArg List.length hxy
      simp only [List.length_append] at this
      omega
    have hxe : x = [] := by
      have := congrArg List.length hxy
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hye : y = [] := by
      have := congrArg List.length hxy
      simp only [List.length_append] at this
      exact List.eq_nil_of_length_eq_zero (by omega)
    have htqw : tq = w := by simpa [hxe, hye] using hxy
    subst htqw
    exact Nat.find_min hPex hlt ⟨q, hqlt, hdq⟩
  have hpure : ∀ u t steps, DerivesIn σ u t steps → (∀ q, Sum.inr q ∉ u) → u = t.map Sum.inl := by
    intro u t steps hdu
    induction hdu with
    | nil => intro _; rfl
    | inl _ ih =>
      intro hno
      simp only [List.map_cons, List.cons.injEq, true_and]
      exact ih (fun q hq => hno q (List.mem_cons_of_mem _ hq))
    | inr _ _ _ _ =>
      intro hno
      exact absurd List.mem_cons_self (hno _)
  rw [← hpure (σ p) w minK hdp hnoPtr]
  exact hσ p hp


/-- Single-pass expansion of a macro word `u` using precomputed terminal table `expList`. -/
def expandByTable (expList : List (List ℕ)) (u : List MacroSymbol) : List ℕ :=
  u.flatMap fun c => match c with | Sum.inl a => [a] | Sum.inr p => expList.getD p []

/-- Helper: strong induction on topological rank shows that any valid DAG table certificate yields
a big-step `DerivesIn` derivation. -/
theorem derivesIn_of_rank_cert {m : ℕ} {table : List (List MacroSymbol)} {expList : List (List ℕ)}
    {rank : List ℕ}
    (hstep : ∀ p < m, rank.getD p 0 ≠ 0 →
      (∀ q, Sum.inr q ∈ table.getD p [] →
        q < m ∧ 0 < rank.getD q 0 ∧ rank.getD q 0 < rank.getD p 0) ∧
      expandByTable expList (table.getD p []) = expList.getD p []) :
    ∀ R, ∀ p < m, 0 < rank.getD p 0 → rank.getD p 0 ≤ R →
      ∃ k, DerivesIn (fun i => table.getD i []) (table.getD p []) (expList.getD p []) k := by
  intro R
  induction R with
  | zero => intro p _ hpos hle; omega
  | succ R ih =>
    intro p hp hpos hle
    rcases hstep p hp (by omega) with ⟨hdeps, hexp⟩
    rw [← hexp]
    have hword : ∀ u : List MacroSymbol,
        (∀ q, Sum.inr q ∈ u → q < m ∧ 0 < rank.getD q 0 ∧ rank.getD q 0 ≤ R) →
        ∃ k, DerivesIn (fun i => table.getD i []) u (expandByTable expList u) k := by
      intro u
      induction u with
      | nil => intro _; exact ⟨0, DerivesIn.nil⟩
      | cons c u' ihu =>
        intro hu
        cases c with
        | inl a =>
          rcases ihu (fun q hq => hu q (List.mem_cons_of_mem _ hq)) with ⟨ku, hdu⟩
          exact ⟨ku, DerivesIn.inl hdu⟩
        | inr q =>
          rcases hu q List.mem_cons_self with ⟨hqm, hqpos, hqle⟩
          rcases ih q hqm hqpos hqle with ⟨kq, hdq⟩
          rcases ihu (fun q' hq' => hu q' (List.mem_cons_of_mem _ hq')) with ⟨ku, hdu⟩
          exact ⟨kq + 1 + ku, DerivesIn.inr hdq hdu⟩
    exact hword (table.getD p []) (fun q hq => by
      rcases hdeps q hq with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, by omega⟩)

/-- Helper: given any `DerivesIn σ C s k` over pointer alphabet `< s.length` with
`∀ p < s.length, σ p <:+: D`, construct explicit lists `(table, expList, rank)` certifying it. -/
theorem exists_rank_cert_of_derivesIn {k : ℕ} {s : List ℕ} {D C : List MacroSymbol}
    {σ : ℕ → List MacroSymbol} {steps : ℕ}
    (hD : IsOver k s.length D) (hC : IsOver k s.length C)
    (hσ : ∀ p < s.length, σ p <:+: D) (hder : DerivesIn σ C s steps) :
    ∃ (table : List (List MacroSymbol)) (expList : List (List ℕ)) (rank : List ℕ),
      table.length = s.length ∧ expList.length = s.length ∧ rank.length = s.length ∧
      (∀ w ∈ table, w <:+: D) ∧
      (∀ p < s.length, rank.getD p 0 ≠ 0 →
        (∀ q, Sum.inr q ∈ table.getD p [] →
          q < s.length ∧ 0 < rank.getD q 0 ∧ rank.getD q 0 < rank.getD p 0) ∧
        expandByTable expList (table.getD p []) = expList.getD p []) ∧
      (∀ q, Sum.inr q ∈ C → q < s.length ∧ 0 < rank.getD q 0) ∧
      expandByTable expList C = s := by
  classical
  let hasDer : ℕ → Prop := fun p => ∃ tp kp, DerivesIn σ (σ p) tp kp
  let table : List (List MacroSymbol) := (List.range s.length).map σ
  let expList : List (List ℕ) := (List.range s.length).map fun p =>
    if h : hasDer p then Classical.choose h else []
  let rank : List ℕ := (List.range s.length).map fun p =>
    if h : hasDer p then Classical.choose (Classical.choose_spec h) + 1 else 0
  have htab : ∀ p < s.length, table.getD p [] = σ p := by
    intro p hp; simp [table, List.getD_eq_getElem?_getD, hp]
  have hexp_spec : ∀ p < s.length, ∀ tp kp, DerivesIn σ (σ p) tp kp →
      expList.getD p [] = tp ∧ rank.getD p 0 = kp + 1 := by
    intro p hp tp kp hdp
    have hh : hasDer p := ⟨tp, kp, hdp⟩
    have hsp := Classical.choose_spec (Classical.choose_spec hh)
    rcases derivesIn_unique hsp hdp with ⟨ht, hk⟩
    constructor
    · simp only [expList, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hp, Option.map_some, Option.getD_some, hh, ↓reduceDIte]
      exact ht
    · simp only [rank, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range hp, Option.map_some, Option.getD_some, hh, ↓reduceDIte]
      omega
  have hrank_nz : ∀ p < s.length, rank.getD p 0 ≠ 0 → hasDer p := by
    intro p hp hnz
    by_contra hno
    simp only [rank, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hp, Option.map_some, Option.getD_some, hno, ↓reduceDIte] at hnz
    exact hnz rfl
  have hexp_word : ∀ u t ku, IsOver k s.length u → DerivesIn σ u t ku →
      expandByTable expList u = t := by
    intro u t ku hover hdu
    induction hdu with
    | nil => rfl
    | @inl a u' t' _ _ ih =>
      change a :: expandByTable expList u' = a :: t'
      rw [ih (fun c hc => hover c (List.mem_cons_of_mem _ hc))]
    | @inr p u' tp tu kp ku' hp hu _ ihu =>
      have hplt : p < s.length := hover (Sum.inr p) List.mem_cons_self
      change expList.getD p [] ++ expandByTable expList u' = tp ++ tu
      rw [(hexp_spec p hplt tp kp hp).1, ihu (fun c hc => hover c (List.mem_cons_of_mem _ hc))]
  refine ⟨table, expList, rank, by simp [table], by simp [expList], by simp [rank], ?_, ?_, ?_, ?_⟩
  · intro w hw
    rcases List.mem_map.mp hw with ⟨p, hp, rfl⟩
    exact hσ p (List.mem_range.mp hp)
  · intro p hp hnz
    rcases hrank_nz p hp hnz with ⟨tp, kp, hdp⟩
    have hsp := hexp_spec p hp tp kp hdp
    have hover_p : IsOver k s.length (σ p) := fun c hc => hD c ((hσ p hp).subset hc)
    rw [htab p hp]
    refine ⟨?_, ?_⟩
    · intro q hq
      have hqlt : q < s.length := hover_p (Sum.inr q) hq
      rcases derivesIn_ptr_mem hdp hq with ⟨tq, kq, hlt, hdq, _⟩
      have hsq := hexp_spec q hqlt tq kq hdq
      omega
    · rw [hsp.1]
      exact hexp_word (σ p) tp kp hover_p hdp
  · intro q hq
    have hqlt : q < s.length := hC (Sum.inr q) hq
    rcases derivesIn_ptr_mem hder hq with ⟨tq, kq, _, hdq, _⟩
    have hsq := hexp_spec q hqlt tq kq hdq
    omega
  · exact hexp_word C s steps hC hder


/-- Interleave macro block words `ws` with literal sentinels `Sum.inl base, ..., Sum.inl (base + ws.length)`. -/
def joinMacroWithSentinels (base : ℕ) : List (List MacroSymbol) → List MacroSymbol
  | [] => [Sum.inl base]
  | w :: ws => Sum.inl base :: (w ++ joinMacroWithSentinels (base + 1) ws)

/-- Exact macro cost of `joinMacroWithSentinels base ws`. -/
theorem wordCost_joinMacroWithSentinels (h base : ℕ) (ws : List (List MacroSymbol)) :
    wordCost h (joinMacroWithSentinels base ws) = (ws.map (wordCost h)).sum + ws.length + 1 := by
  induction ws generalizing base with
  | nil => simp [joinMacroWithSentinels, wordCost, symCost]
  | cons w ws ih =>
    change 1 + wordCost h (w ++ joinMacroWithSentinels (base + 1) ws) = _
    rw [wordCost_append, ih (base + 1)]
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- `IsOver` preservation for `joinMacroWithSentinels`. -/
theorem isOver_joinMacroWithSentinels {k m base : ℕ} {ws : List (List MacroSymbol)}
    (hws : ∀ w ∈ ws, IsOver k m w) (hbase : base + ws.length < k) :
    IsOver k m (joinMacroWithSentinels base ws) := by
  induction ws generalizing base with
  | nil =>
    intro c hc; simp only [joinMacroWithSentinels, List.mem_singleton] at hc
    subst hc; simpa using hbase
  | cons w ws ih =>
    intro c hc
    simp only [joinMacroWithSentinels, List.mem_cons, List.mem_append] at hc
    rcases hc with rfl | hw | htail
    · simp; omega
    · exact hws w List.mem_cons_self c hw
    · exact ih (fun w' hw' => hws w' (List.mem_cons_of_mem _ hw')) (by simp at hbase; omega) c htail

/-- Every block `ws[i]` is an infix of `joinMacroWithSentinels base ws`. -/
theorem getElem_infix_joinMacroWithSentinels (base : ℕ) (ws : List (List MacroSymbol))
    (i : Fin ws.length) :
    ws[i.1] <:+: joinMacroWithSentinels base ws := by
  induction ws generalizing base with
  | nil => exact absurd i.2 (by simp)
  | cons w ws ih =>
    rcases i with ⟨idx, hidx⟩
    cases idx with
    | zero =>
      exact ⟨[Sum.inl base], joinMacroWithSentinels (base + 1) ws, by simp [joinMacroWithSentinels]⟩
    | succ i' =>
      have hi' : i' < ws.length := by simp at hidx; omega
      rcases ih (base + 1) ⟨i', hi'⟩ with ⟨x, y, hxy⟩
      refine ⟨Sum.inl base :: (w ++ x), y, ?_⟩
      simp only [joinMacroWithSentinels, List.cons_append, List.append_assoc, List.getElem_cons_succ]
      rw [List.append_assoc] at hxy
      rw [hxy]

/-- Forward block-by-block derivation for `joinMacroWithSentinels`. -/
theorem derivesIn_joinMacroWithSentinels {σ : ℕ → List MacroSymbol} (base : ℕ)
    (ws : List (List MacroSymbol)) (bs : List (List ℕ)) (hlen : ws.length = bs.length)
    (hder : ∀ i : Fin bs.length, ∃ ki, DerivesIn σ (ws[i.1]'(by omega)) bs[i.1] ki) :
    ∃ k, DerivesIn σ (joinMacroWithSentinels base ws) (joinWithSentinels base bs) k := by
  induction ws generalizing base bs with
  | nil =>
    have hbs : bs = [] := List.eq_nil_of_length_eq_zero hlen.symm
    subst hbs; exact ⟨0, DerivesIn.inl DerivesIn.nil⟩
  | cons w ws ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      rcases hder ⟨0, by simp⟩ with ⟨k0, hd0⟩
      rcases ih (base + 1) bs (by simp at hlen; omega) (fun i => by
        simpa using hder ⟨i.1 + 1, by simp⟩) with ⟨kt, hdt⟩
      exact ⟨k0 + kt, DerivesIn.inl (derivesIn_append hd0 hdt)⟩

/-- Helper: splitting a derivation of `b ++ s0 :: rest` (where `b < base ≤ s0` and all pointers in
`u` are sentinel-free of length `≥ 3`) cleanly at the sentinel boundary. -/
theorem split_derivesIn_before_sent {σ : ℕ → List MacroSymbol} {τ : ℕ → List ℕ} {base s0 : ℕ}
    (hs0 : base ≤ s0) (hτ : ∀ p tp kp, DerivesIn σ (σ p) tp kp → τ p = tp) :
    ∀ {u : List MacroSymbol} {b rest : List ℕ} {k : ℕ},
      (∀ a ∈ b, a < base) →
      (∀ p, Sum.inr p ∈ u → 3 ≤ (τ p).length ∧ ∀ a ∈ τ p, a < base) →
      DerivesIn σ u (b ++ s0 :: rest) k →
      ∃ w v kw kv, u = w ++ v ∧ DerivesIn σ w b kw ∧ DerivesIn σ v (s0 :: rest) kv
  | [], b, rest, k, _, _, h => by
    generalize ht : b ++ s0 :: rest = t at h
    cases h
    have := congrArg List.length ht; simp at this
  | Sum.inl a :: u', [], rest, k, _, _, h =>
    ⟨[], Sum.inl a :: u', 0, k, rfl, DerivesIn.nil, h⟩
  | Sum.inl a :: u', b0 :: b', rest, k, hb, hptr, h => by
    generalize ht : (b0 :: b') ++ s0 :: rest = t at h
    cases h with
    | inl hrest =>
      simp only [List.cons_append, List.cons.injEq] at ht
      rcases ht with ⟨rfl, rfl⟩
      rcases split_derivesIn_before_sent hs0 hτ (fun x hx => hb x (List.mem_cons_of_mem _ hx))
        (fun p hp => hptr p (List.mem_cons_of_mem _ hp)) hrest with ⟨w, v, kw, kv, rfl, hdw, hdv⟩
      exact ⟨Sum.inl b0 :: w, v, kw, kv, rfl, DerivesIn.inl hdw, hdv⟩
  | Sum.inr p :: u', b, rest, k, hb, hptr, h => by
    generalize ht : b ++ s0 :: rest = t at h
    cases h with
    | @inr _ _ tp tu kp ku hp hu =>
      have htp_eq : τ p = tp := hτ p tp kp hp
      rcases hptr p List.mem_cons_self with ⟨hlen3, hltp⟩
      rw [htp_eq] at hlen3 hltp
      have hle : tp.length ≤ b.length := by
        by_contra hgt
        have hidx : b.length < tp.length := by omega
        have hget := congrArg (fun L => L[b.length]?) ht.symm
        rw [List.getElem?_append_left hidx, List.getElem?_eq_getElem hidx,
          List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.some.injEq] at hget
        have := hltp (tp[b.length]'hidx) (List.getElem_mem hidx); omega
      have hb_split : b = tp ++ b.drop tp.length := by
        have htake : b.take tp.length = tp := by
          have h1 := congrArg (List.take tp.length) ht.symm
          rw [List.take_left, List.take_append_of_le_length hle] at h1; exact h1.symm
        conv_lhs => rw [← List.take_append_drop tp.length b, htake]
      have htu_eq : tu = b.drop tp.length ++ s0 :: rest := by
        have h1 := congrArg (List.drop tp.length) ht.symm
        rw [List.drop_left, List.drop_append_of_le_length hle] at h1; exact h1
      rw [htu_eq] at hu
      rcases split_derivesIn_before_sent hs0 hτ
        (fun x hx => hb x (List.mem_of_mem_drop hx))
        (fun q hq => hptr q (List.mem_cons_of_mem _ hq)) hu with ⟨w, v, kw, kv, rfl, hdw, hdv⟩
      refine ⟨Sum.inr p :: w, v, kp + 1 + kw, kv, rfl, ?_, hdv⟩
      rw [hb_split]; exact DerivesIn.inr hp hdw

/-- **Sentinel-Free Macro Block Decomposition (`derivesIn_joinWithSentinels_decomp`):**
Any macro word `u` deriving `joinWithSentinels base bs` whose pointers all expand to sentinel-free
strings of length `≥ 3` decomposes uniquely as `joinMacroWithSentinels base ws` with `ws[i]`
deriving `bs[i]`. -/
theorem derivesIn_joinWithSentinels_decomp {σ : ℕ → List MacroSymbol} {τ : ℕ → List ℕ}
    (hτ : ∀ p tp kp, DerivesIn σ (σ p) tp kp → τ p = tp) :
    ∀ {base : ℕ} {bs : List (List ℕ)} {u : List MacroSymbol} {k : ℕ},
      (∀ b ∈ bs, ∀ a ∈ b, a < base) →
      (∀ p, Sum.inr p ∈ u → 3 ≤ (τ p).length ∧ ∀ a ∈ τ p, a < base) →
      DerivesIn σ u (joinWithSentinels base bs) k →
      ∃ ws : List (List MacroSymbol), ∃ hlen : ws.length = bs.length,
        u = joinMacroWithSentinels base ws ∧
        ∀ i : Fin bs.length, ∃ ki, DerivesIn σ (ws[i.1]'(by rw [hlen]; exact i.2)) bs[i.1] ki
  | base, [], u, k, _, hptr, hder => by
    cases u with
    | nil => cases hder
    | cons c u' =>
      cases c with
      | inl a =>
        cases hder with
        | inl hnil =>
          cases u' with
          | nil => exact ⟨[], rfl, rfl, fun i => absurd i.2 (by simp)⟩
          | cons c' u'' =>
            cases c' with
            | inl _ => cases hnil
            | inr q =>
              generalize ht0 : ([] : List ℕ) = t0 at hnil
              cases hnil with
              | @inr _ _ tq tu' kq _ hq _ =>
                have := (hptr q (List.mem_cons_of_mem _ List.mem_cons_self)).1
                rw [hτ q tq kq hq] at this
                have h0 := congrArg List.length ht0; simp at h0; omega
      | inr p =>
        dsimp only [joinWithSentinels] at hder
        generalize ht1 : [base] = t1 at hder
        cases hder with
        | @inr _ _ tp tu kp _ hp _ =>
          have := (hptr p List.mem_cons_self).1; rw [hτ p tp kp hp] at this
          have h1 := congrArg List.length ht1; simp at h1; omega
  | base, b :: bs, u, k, hlt, hptr, hder => by
    cases u with
    | nil => cases hder
    | cons c u' =>
      cases c with
      | inr p =>
        dsimp only [joinWithSentinels] at hder
        generalize ht1 : base :: (b ++ joinWithSentinels (base + 1) bs) = t1 at hder
        cases hder with
        | @inr _ _ tp tu kp _ hp _ =>
          rcases hptr p List.mem_cons_self with ⟨hlen3, hltp⟩
          rw [hτ p tp kp hp] at hlen3 hltp
          cases tp with
          | nil => simp at hlen3
          | cons t0 tp' =>
            have h0 := congrArg List.head? ht1.symm
            simp only [List.cons_append, List.head?_cons, Option.some.injEq] at h0
            have := hltp t0 List.mem_cons_self; omega
      | inl a =>
        cases hder with
        | inl hrest =>
          have hhead : ∃ rest', joinWithSentinels (base + 1) bs = (base + 1) :: rest' := by
            cases bs with
            | nil => exact ⟨[], rfl⟩
            | cons b' bs' => exact ⟨b' ++ joinWithSentinels (base + 2) bs', rfl⟩
          rcases hhead with ⟨rest', hrestEq⟩
          rw [hrestEq] at hrest
          rcases split_derivesIn_before_sent (base := base) (s0 := base + 1) (by omega) hτ
            (hlt b List.mem_cons_self) (fun p hp => hptr p (List.mem_cons_of_mem _ hp)) hrest with
            ⟨w, v, kw, kv, rfl, hdw, hdv⟩
          rw [← hrestEq] at hdv
          rcases derivesIn_joinWithSentinels_decomp hτ (base := base + 1) (bs := bs)
            (fun b' hb' x hx => by have := hlt b' (List.mem_cons_of_mem _ hb') x hx; omega)
            (fun p hp => by
              rcases hptr p (List.mem_cons_of_mem _ (List.mem_append_right _ hp)) with ⟨h1, h2⟩
              exact ⟨h1, fun x hx => by have := h2 x hx; omega⟩) hdv with
            ⟨ws, hlen, hvEq, hws⟩
          refine ⟨w :: ws, by simp [hlen], by simp [joinMacroWithSentinels, hvEq], fun i => ?_⟩
          rcases i with ⟨idx, hidx⟩
          cases idx with
          | zero => exact ⟨kw, hdw⟩
          | succ i' =>
            have hi' : i' < bs.length := by simp at hidx; omega
            simpa using hws ⟨i', hi'⟩

/-- Any nonempty sentinel-free literal infix `u.map Sum.inl` of `joinMacroWithSentinels base ws`
must be an infix of some single macro block `ws[i]`. -/
theorem infix_macroBlock_of_no_sent (base : ℕ) (ws : List (List MacroSymbol))
    {u : List ℕ} (hne : u ≠ []) (hu : ∀ a ∈ u, a < base)
    (hinf : u.map Sum.inl <:+: joinMacroWithSentinels base ws) :
    ∃ i : Fin ws.length, u.map Sum.inl <:+: ws[i.1] := by
  induction ws generalizing base with
  | nil =>
    rcases hinf with ⟨x, y, hxy⟩
    have hl := congrArg List.length hxy
    simp only [joinMacroWithSentinels, List.length_append, List.length_map, List.length_singleton] at hl
    have hu1 : 1 ≤ u.length := List.length_pos_of_ne_nil hne
    have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hy : y = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; subst hy; simp only [List.nil_append, List.append_nil] at hxy
    cases u with
    | nil => exact (hne rfl).elim
    | cons a u' =>
      simp only [joinMacroWithSentinels, List.map_cons, List.cons.injEq, Sum.inl.injEq] at hxy
      have := hu a List.mem_cons_self; omega
  | cons w ws ih =>
    rcases hinf with ⟨x, y, hxy⟩
    cases x with
    | nil =>
      cases u with
      | nil => exact (hne rfl).elim
      | cons a u' =>
        simp only [joinMacroWithSentinels, List.nil_append, List.map_cons, List.cons_append,
          List.cons.injEq, Sum.inl.injEq] at hxy
        have := hu a List.mem_cons_self; omega
    | cons x0 xs =>
      simp only [joinMacroWithSentinels, List.cons_append, List.cons.injEq] at hxy
      rcases hxy with ⟨_, hrest⟩
      by_cases hle : xs.length + u.length ≤ w.length
      · refine ⟨⟨0, by simp⟩, w.take xs.length, w.drop (xs.length + u.length), ?_⟩
        have hu_eq : u.map Sum.inl = (w.drop xs.length).take u.length := by
          have h1 := congrArg (fun L => (L.drop xs.length).take u.length) hrest
          simp only [List.append_assoc, List.drop_left] at h1
          have htake : (u.map Sum.inl ++ y).take u.length = u.map Sum.inl := by
            rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          rw [htake, List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp; omega)] at h1
          exact h1
        calc w.take xs.length ++ u.map Sum.inl ++ w.drop (xs.length + u.length)
            = w.take xs.length ++ ((w.drop xs.length).take u.length ++ (w.drop xs.length).drop u.length) := by
              rw [List.append_assoc, ← hu_eq, List.drop_drop]
          _ = w.take xs.length ++ w.drop xs.length := by rw [List.take_append_drop]
          _ = w := List.take_append_drop xs.length w
      · by_cases hge : w.length ≤ xs.length
        · have hinf' : u.map Sum.inl <:+: joinMacroWithSentinels (base + 1) ws := by
            refine ⟨xs.drop w.length, y, ?_⟩
            have h1 := congrArg (List.drop w.length) hrest
            rw [List.drop_left, List.append_assoc, List.drop_append_of_le_length hge] at h1
            simpa [List.append_assoc] using h1
          rcases ih (base + 1) (fun a ha => by have := hu a ha; omega) hinf' with ⟨i, hi⟩
          exact ⟨⟨i.1 + 1, by simp⟩, hi⟩
        · have hidx : w.length - xs.length < u.length := by omega
          have hget := congrArg (fun L => L[w.length]?) hrest
          have hL : (xs ++ u.map Sum.inl ++ y)[w.length]? =
              some (Sum.inl (u[w.length - xs.length]'hidx)) := by
            rw [List.append_assoc, List.getElem?_append_right (by omega),
              List.getElem?_append_left (by simp; omega), List.getElem?_map,
              List.getElem?_eq_getElem hidx, Option.map_some]
          have hR : (w ++ joinMacroWithSentinels (base + 1) ws)[w.length]? =
              some (Sum.inl (base + 1)) := by
            rw [List.getElem?_append_right (le_refl _), Nat.sub_self]
            cases ws <;> simp [joinMacroWithSentinels]
          rw [hL, hR, Option.some.injEq, Sum.inl.injEq] at hget
          have := hu _ (List.getElem_mem hidx); omega

/-- Internal-macro two-occurrence lemma: in any internal macro derivation `DerivesIn σ C s k`
with `σ p <:+: C`, every pointer `Sum.inr p ∈ C` expands to a string `tp` that occurs **twice
disjointly** in `s`. -/
theorem imdcp_ptr_two_occ {σ : ℕ → List MacroSymbol} {C : List MacroSymbol} {s : List ℕ} {k p : ℕ}
    (hσp : σ p <:+: C) (hp : Sum.inr p ∈ C) (hder : DerivesIn σ C s k) :
    ∃ tp kp, DerivesIn σ (σ p) tp kp ∧ ∃ x y z : List ℕ, x ++ tp ++ y ++ tp ++ z = s := by
  rcases List.append_of_mem hp with ⟨a1, b1, hC1⟩
  rcases hσp with ⟨a2, b2, hC2⟩
  have hnot_in : ¬ (a2.length ≤ a1.length ∧ a1.length < a2.length + (σ p).length) := by
    rintro ⟨hlo, hhi⟩
    have hmem_σ : Sum.inr p ∈ σ p := by
      have hidx : a1.length - a2.length < (σ p).length := by omega
      have h1 := congrArg (fun L => L[a1.length]?) (hC1.symm.trans hC2.symm)
      rw [List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        List.append_assoc, List.getElem?_append_right hlo, List.getElem?_append_left hidx,
        List.getElem?_eq_getElem hidx, Option.some.injEq] at h1
      rw [h1]; exact List.getElem_mem hidx
    rcases derivesIn_ptr_mem hder hp with ⟨tp, kp, _, hdp, _⟩
    rcases derivesIn_ptr_mem hdp hmem_σ with ⟨tp', kp', hlt, hdp', _⟩
    rcases derivesIn_unique hdp hdp' with ⟨_, hkEq⟩
    omega
  have hdisj : (∃ u v w, C = u ++ [Sum.inr p] ++ v ++ σ p ++ w) ∨
      (∃ u v w, C = u ++ σ p ++ v ++ [Sum.inr p] ++ w) := by
    by_cases hlt : a1.length < a2.length
    · left
      refine ⟨a1, b1.take (a2.length - a1.length - 1), b2, ?_⟩
      have hmid : a1 ++ [Sum.inr p] ++ b1.take (a2.length - a1.length - 1) = a2 := by
        have htake := congrArg (List.take a2.length) (hC1.symm.trans hC2.symm)
        rw [List.append_assoc, List.take_left] at htake
        have hlen1 : (a1 ++ [Sum.inr p]).length ≤ a2.length := by simp; omega
        rw [show a1 ++ Sum.inr p :: b1 = (a1 ++ [Sum.inr p]) ++ b1 by simp [List.append_assoc],
          List.take_append, List.take_of_length_le hlen1] at htake
        have hsub : a2.length - (a1 ++ [Sum.inr p]).length = a2.length - a1.length - 1 := by simp; omega
        rw [hsub] at htake; exact htake
      calc C = a2 ++ σ p ++ b2 := hC2.symm
        _ = (a1 ++ [Sum.inr p] ++ b1.take (a2.length - a1.length - 1)) ++ σ p ++ b2 := by rw [hmid]
    · right
      have hge : a2.length + (σ p).length ≤ a1.length := by omega
      refine ⟨a2, b2.take (a1.length - (a2.length + (σ p).length)), b1, ?_⟩
      have hmid : a2 ++ σ p ++ b2.take (a1.length - (a2.length + (σ p).length)) = a1 := by
        have htake := congrArg (List.take a1.length) (hC2.trans hC1)
        rw [List.take_left, List.append_assoc] at htake
        have hlen2 : (a2 ++ σ p).length ≤ a1.length := by simp; omega
        rw [← List.append_assoc, List.take_append, List.take_of_length_le hlen2] at htake
        have hsub : a1.length - (a2 ++ σ p).length = a1.length - (a2.length + (σ p).length) := by simp
        rw [hsub] at htake; exact htake
      calc C = a1 ++ Sum.inr p :: b1 := hC1
        _ = a1 ++ [Sum.inr p] ++ b1 := by simp [List.append_assoc]
        _ = (a2 ++ σ p ++ b2.take (a1.length - (a2.length + (σ p).length))) ++ [Sum.inr p] ++ b1 := by rw [hmid]
  rcases hdisj with ⟨u, v, w, hCeq⟩ | ⟨u, v, w, hCeq⟩
  · rw [hCeq] at hder
    rcases derivesIn_split hder with ⟨tu1, tw, _, _, h1, _, hdu1, hdw⟩
    rcases derivesIn_split hdu1 with ⟨tu2, tσ, _, _, h2, _, hdu2, hdσ⟩
    rcases derivesIn_split hdu2 with ⟨tu3, tv, _, _, h3, _, hdu3, hdv⟩
    rcases derivesIn_split hdu3 with ⟨tu, tp1, _, _, h4, _, hdu, hdp1⟩
    cases hdp1 with
    | inr hdp hnil =>
      cases hnil
      rcases derivesIn_unique hdp hdσ with ⟨hEq, _⟩
      exact ⟨tσ, _, hdσ, tu, tv, tw, by simp [h1, h2, h3, h4, hEq, List.append_assoc]⟩
  · rw [hCeq] at hder
    rcases derivesIn_split hder with ⟨tu1, tw, _, _, h1, _, hdu1, hdw⟩
    rcases derivesIn_split hdu1 with ⟨tu2, tp1, _, _, h2, _, hdu2, hdp1⟩
    rcases derivesIn_split hdu2 with ⟨tu3, tv, _, _, h3, _, hdu3, hdv⟩
    rcases derivesIn_split hdu3 with ⟨tu, tσ, _, _, h4, _, hdu, hdσ⟩
    cases hdp1 with
    | inr hdp hnil =>
      cases hnil
      rcases derivesIn_unique hdp hdσ with ⟨hEq, _⟩
      exact ⟨tσ, _, hdσ, tu, tv, tw, by simp [h1, h2, h3, h4, hEq, List.append_assoc]⟩

end PNP.SS82BidirectionalMacroAndKP18UniversalityCore
