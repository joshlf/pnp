/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Find
import PNP.Buchi62OmegaAutomataCore

/-!
# Büchi (`1962`) Ramsey Complementation Core (`Buchi62RamseyComplementationCore`)

This module formalizes J. Richard Büchi's Ramsey-theoretic complementation theorem for
nondeterministic Büchi automata (`NBW`) from *On a Decision Method in Restricted Second Order
Arithmetic* (1962, `doi:10.1016/s0049-237x(09)70564-6`; reprinted in *The Collected Works of
J. Richard Büchi*, `doi:10.1007/978-1-4613-8928-6_23`).

## Main Contents

1. **Infinite Ramsey Theorem for Pairs (`buchi62_infinite_ramsey_pairs`):**
   - Self-contained proof that every finite coloring `c : ℕ → ℕ → C` admits a strictly increasing
     monochromatic sequence `k : ℕ → ℕ` with `c (k i) (k j) = col` for all `i < j`.
2. **Büchi Transition-Profile Monoid & Finite-Index Congruence (`BuchiProfile`):**
   - For an `n`-state `NBW` `A`, `BuchiProfile n` records pairs of Boolean `n × n` matrices
     `(reach, hit)` tracking finite runs `q →_u q'` and accepting finite runs `q →_u^F q'`.
   - Exact cardinality `Fintype.card (BuchiProfile n) = 2 ^ (2 * n * n)` (`buchiProfile_card`),
     associative multiplication (`profileMul_assoc`), monoid homomorphism (`wordProfile_append`),
     two-sided congruence (`buchiCongruence_two_sided`), and regularity of every congruence class
     (`profileLang_isRegular`).
3. **Büchi Saturation & Ramsey Decomposition:**
   - Full saturation (`buchi62_congruence_saturation`): for any congruence classes `U_P, V_Q`,
     `U_P · V_Q^ω` is either contained in `A.lang` or disjoint from `A.lang`.
   - Algebraic idempotent characterization (`mem_lang_iff_linkedPair`): for idempotent `Q`
     (`Q * Q = Q`), membership of `w ∈ U_P · V_Q^ω` in `A.lang` is decided by `LinkedPair A P Q`.
   - Ramsey covering (`ramsey_profile_decomp`) and exact complement decomposition
     (`compl_lang_eq_iUnion_unlinked`).
4. **Constructive Complementation & Boolean Algebra Closure (`buchi62_nbw_complement`):**
   - Computable finite-alphabet enumeration class `FinAlpha` and fixed-point computation of the
     reachable transition monoid `reachableProfiles A`.
   - Explicit computable complement automaton `nbwComplement A` built via `nbwListUnion` over
     idempotent profile classes using `nbwOfDFAs`, proving `(nbwComplement A).lang = (A.lang)ᶜ`
     (`nbwComplement_lang`), together with difference (`nbwDiff`) and full Boolean closure
     (`buchi62_nbw_boolean_closure`).
-/

namespace PNP.Buchi62RamseyComplementationCore

open PNP.Buchi62OmegaAutomataCore

/-! ## Section 1: Infinite Ramsey Theorem for Pairs -/

-- One inductive step of Ramsey's theorem for pairs: given an unbounded subset `S ⊆ ℕ`, extracts
-- its least element `x`, picks a color `col : C`, and shrinks `S` to an unbounded subset of
-- elements strictly above `x` all colored `col` with `x`.
private noncomputable def ramseyStep {C : Type} [Fintype C] (c : ℕ → ℕ → C)
    (state : { S : Set ℕ // InfOften (fun x => x ∈ S) }) :
    { S : Set ℕ // InfOften (fun x => x ∈ S) } :=
  let S := state.1
  let hS := state.2
  let x := @Nat.find (fun n => n ∈ S) (Classical.decPred _)
    (by obtain ⟨n, _, hn⟩ := hS 0; exact ⟨n, hn⟩)
  have hgt : InfOften (fun y => y ∈ S ∧ x < y) := fun N => by
    obtain ⟨y, hy, hyS⟩ := hS (max N (x + 1))
    exact ⟨y, le_trans (le_max_left _ _) hy, hyS,
      lt_of_lt_of_le (Nat.lt_succ_self x) (le_trans (le_max_right _ _) hy)⟩
  let hex := exists_infOften_eq_of_fintype hgt (fun y => c x y)
  let col := Classical.choose hex
  let hcol := Classical.choose_spec hex
  ⟨{ y | y ∈ S ∧ x < y ∧ c x y = col }, fun N => by
    obtain ⟨y, hy, ⟨hyS, hxy⟩, hyc⟩ := hcol N
    exact ⟨y, hy, hyS, hxy, hyc⟩⟩

-- Iterated Ramsey state sequence starting from `Set.univ`.
private noncomputable def ramseySeq {C : Type} [Fintype C] (c : ℕ → ℕ → C) :
    ℕ → { S : Set ℕ // InfOften (fun x => x ∈ S) }
  | 0 => ⟨Set.univ, fun N => ⟨N, le_refl _, trivial⟩⟩
  | n + 1 => ramseyStep c (ramseySeq c n)

-- Chosen minimum element at step `n` of the Ramsey extraction.
private noncomputable def ramseyElem {C : Type} [Fintype C] (c : ℕ → ℕ → C) (n : ℕ) : ℕ :=
  @Nat.find (fun x => x ∈ (ramseySeq c n).1) (Classical.decPred _)
    (by obtain ⟨x, _, hx⟩ := (ramseySeq c n).2 0; exact ⟨x, hx⟩)

-- Color chosen at step `n` of the Ramsey extraction.
private noncomputable def ramseyColor {C : Type} [Fintype C] (c : ℕ → ℕ → C) (n : ℕ) : C :=
  let S := (ramseySeq c n).1
  let hS := (ramseySeq c n).2
  let x := ramseyElem c n
  have hgt : InfOften (fun y => y ∈ S ∧ x < y) := fun N => by
    obtain ⟨y, hy, hyS⟩ := hS (max N (x + 1))
    exact ⟨y, le_trans (le_max_left _ _) hy, hyS,
      lt_of_lt_of_le (Nat.lt_succ_self x) (le_trans (le_max_right _ _) hy)⟩
  Classical.choose (exists_infOften_eq_of_fintype hgt (fun y => c x y))

/-- Every element of `(ramseySeq c (n + 1)).1` lies in `(ramseySeq c n).1`, is strictly greater
than `ramseyElem c n`, and receives color `ramseyColor c n` from `ramseyElem c n`. -/
private theorem mem_ramseySeq_succ {C : Type} [Fintype C] (c : ℕ → ℕ → C) (n y : ℕ)
    (hy : y ∈ (ramseySeq c (n + 1)).1) :
    y ∈ (ramseySeq c n).1 ∧ ramseyElem c n < y ∧ c (ramseyElem c n) y = ramseyColor c n :=
  hy

/-- `ramseyElem c n` belongs to `(ramseySeq c n).1`. -/
private theorem ramseyElem_mem {C : Type} [Fintype C] (c : ℕ → ℕ → C) (n : ℕ) :
    ramseyElem c n ∈ (ramseySeq c n).1 :=
  @Nat.find_spec (fun x => x ∈ (ramseySeq c n).1) (Classical.decPred _) _

/-- `ramseySeq` is antitone with respect to set inclusion. -/
private theorem ramseySeq_antitone {C : Type} [Fintype C] (c : ℕ → ℕ → C) {m n : ℕ} (h : m ≤ n) :
    (ramseySeq c n).1 ⊆ (ramseySeq c m).1 := by
  induction h with
  | refl => exact Set.Subset.rfl
  | step _ ih =>
    intro y hy
    exact ih (mem_ramseySeq_succ c _ y hy).1

/-- **Infinite Ramsey Theorem for Pairs (`buchi62_infinite_ramsey_pairs`):** Every finite coloring
`c : ℕ → ℕ → C` of pairs of natural numbers admits a color `col : C` and a strictly increasing
sequence `k : ℕ → ℕ` such that `c (k i) (k j) = col` for all `i < j`. -/
theorem buchi62_infinite_ramsey_pairs {C : Type} [Fintype C] (c : ℕ → ℕ → C) :
    ∃ (col : C) (k : ℕ → ℕ), StrictMono k ∧ ∀ i j, i < j → c (k i) (k j) = col := by
  have hmem_succ : ∀ i j, i < j → ramseyElem c j ∈ (ramseySeq c (i + 1)).1 := by
    intro i j hij
    exact ramseySeq_antitone c hij (ramseyElem_mem c j)
  have hmono_x : StrictMono (ramseyElem c) := by
    intro i j hij
    exact (mem_ramseySeq_succ c i (ramseyElem c j) (hmem_succ i j hij)).2.1
  have hcol_x : ∀ i j, i < j → c (ramseyElem c i) (ramseyElem c j) = ramseyColor c i := by
    intro i j hij
    exact (mem_ramseySeq_succ c i (ramseyElem c j) (hmem_succ i j hij)).2.2
  have hinfTrue : InfOften (fun _ : ℕ => True) := fun N => ⟨N, le_refl _, trivial⟩
  obtain ⟨col, hcolInf⟩ := exists_infOften_eq_of_fintype hinfTrue (ramseyColor c)
  have hinfCol : InfOften (fun n => ramseyColor c n = col) := fun N =>
    let ⟨n, hn, _, hnc⟩ := hcolInf N; ⟨n, hn, hnc⟩
  let idx := leastWitnessSeq (fun n => ramseyColor c n = col) hinfCol
  have hidx_mono : StrictMono idx := leastWitnessSeq_strictMono _ hinfCol
  have hidx_col : ∀ m, ramseyColor c (idx m) = col := leastWitnessSeq_spec _ hinfCol
  refine ⟨col, fun m => ramseyElem c (idx m), hmono_x.comp hidx_mono, fun i j hij => ?_⟩
  rw [hcol_x (idx i) (idx j) (hidx_mono hij), hidx_col i]

/-! ## Section 2: Büchi Transition-Profile Monoid & Finite-Index Congruence -/

/-- A Büchi transition profile for an `n`-state `NBW`: two `n × n` Boolean matrices recording
whether a finite run (`reach`) and an accepting finite run (`hit`) connect each pair of states. -/
structure BuchiProfile (n : ℕ) where
  -- Reachability matrix `reach q q' = true` iff `q →_u q'`.
  reach : Fin n → Fin n → Bool
  -- Accepting-visit reachability matrix `hit q q' = true` iff `q →_u^F q'`.
  hit : Fin n → Fin n → Bool

/-- Extensionality for `BuchiProfile`. -/
@[ext] theorem BuchiProfile.ext {n : ℕ} {P Q : BuchiProfile n}
    (hr : ∀ q q', P.reach q q' = Q.reach q q')
    (hh : ∀ q q', P.hit q q' = Q.hit q q') : P = Q := by
  cases P; cases Q
  congr
  · funext q q'; exact hr q q'
  · funext q q'; exact hh q q'

/-- Computable `DecidableEq` instance for `BuchiProfile n`. -/
instance instDecidableEqBuchiProfile (n : ℕ) : DecidableEq (BuchiProfile n) := fun P Q =>
  if h : (List.finRange n).all (fun q =>
      (List.finRange n).all (fun q' => P.reach q q' == Q.reach q q' && P.hit q q' == Q.hit q q'))
  then isTrue (by
    apply BuchiProfile.ext
    · intro q q'
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
        beq_iff_eq] at h
      exact (h q q').1
    · intro q q'
      simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.and_eq_true,
        beq_iff_eq] at h
      exact (h q q').2)
  else isFalse (by
    intro heq
    subst heq
    apply h
    simp)

/-- Equivalence between `BuchiProfile n` and pairs of `n × n` Boolean matrices. -/
def buchiProfileEquiv (n : ℕ) :
    BuchiProfile n ≃ (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool) where
  toFun P := (P.reach, P.hit)
  invFun p := ⟨p.1, p.2⟩
  left_inv := fun ⟨_, _⟩ => rfl
  right_inv := fun ⟨_, _⟩ => rfl

/-- `Fintype` instance for `BuchiProfile n`. -/
instance instFintypeBuchiProfile (n : ℕ) : Fintype (BuchiProfile n) :=
  Fintype.ofEquiv _ (buchiProfileEquiv n).symm

/-- Exact finite-index bound: `|BuchiProfile n| = 2 ^ (2 * n * n)`. -/
theorem buchiProfile_card (n : ℕ) :
    Fintype.card (BuchiProfile n) = 2 ^ (2 * n * n) := by
  rw [Fintype.card_congr (buchiProfileEquiv n), Fintype.card_prod]
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [← pow_mul, ← pow_add]
  congr 1
  have h : n * n + n * n = 2 * n * n := by
    rw [Nat.two_mul, Nat.add_mul]
  exact h

/-- Identity profile for the empty word `[]` of an `NBW` `A`. -/
def profileOne {α : Type} (A : NBW α) : BuchiProfile A.states where
  reach q q' := decide (q = q')
  hit q q' := decide (q = q') && A.accept q

/-- Single-letter transition profile of `A` on `a : α`. -/
def profileChar {α : Type} (A : NBW α) (a : α) : BuchiProfile A.states where
  reach q q' := A.step q a q'
  hit q q' := A.step q a q' && (A.accept q || A.accept q')

/-- Associative composition of Büchi transition profiles. -/
def profileMul {n : ℕ} (P Q : BuchiProfile n) : BuchiProfile n where
  reach q q₂ := (List.finRange n).any fun q₁ => P.reach q q₁ && Q.reach q₁ q₂
  hit q q₂ := (List.finRange n).any fun q₁ =>
    (P.hit q q₁ && Q.reach q₁ q₂) || (P.reach q q₁ && Q.hit q₁ q₂)

/-- `reach` specification for `profileMul`. -/
theorem profileMul_reach_iff {n : ℕ} (P Q : BuchiProfile n) (q q₂ : Fin n) :
    (profileMul P Q).reach q q₂ = true ↔ ∃ q₁ : Fin n, P.reach q q₁ = true ∧ Q.reach q₁ q₂ = true := by
  simp [profileMul]

/-- `hit` specification for `profileMul`. -/
theorem profileMul_hit_iff {n : ℕ} (P Q : BuchiProfile n) (q q₂ : Fin n) :
    (profileMul P Q).hit q q₂ = true ↔
      ∃ q₁ : Fin n, (P.hit q q₁ = true ∧ Q.reach q₁ q₂ = true) ∨
                    (P.reach q q₁ = true ∧ Q.hit q₁ q₂ = true) := by
  simp [profileMul]

/-- Associativity of `profileMul`. -/
theorem profileMul_assoc {n : ℕ} (P Q R : BuchiProfile n) :
    profileMul (profileMul P Q) R = profileMul P (profileMul Q R) := by
  apply BuchiProfile.ext
  · intro q q₃
    apply Bool.eq_iff_iff.mpr
    simp only [profileMul_reach_iff]
    constructor
    · rintro ⟨q₂, ⟨q₁, hp, hq⟩, hr⟩
      exact ⟨q₁, hp, q₂, hq, hr⟩
    · rintro ⟨q₁, hp, q₂, hq, hr⟩
      exact ⟨q₂, ⟨q₁, hp, hq⟩, hr⟩
  · intro q q₃
    apply Bool.eq_iff_iff.mpr
    simp only [profileMul_hit_iff, profileMul_reach_iff]
    constructor
    · rintro ⟨q₂, ⟨⟨q₁, ⟨hp, hq⟩ | ⟨hp, hq⟩⟩, hr⟩ | ⟨⟨q₁, hp, hq⟩, hr⟩⟩
      · exact ⟨q₁, Or.inl ⟨hp, q₂, hq, hr⟩⟩
      · exact ⟨q₁, Or.inr ⟨hp, q₂, Or.inl ⟨hq, hr⟩⟩⟩
      · exact ⟨q₁, Or.inr ⟨hp, q₂, Or.inr ⟨hq, hr⟩⟩⟩
    · rintro ⟨q₁, ⟨hp, q₂, hq, hr⟩ | ⟨hp, q₂, ⟨hq, hr⟩ | ⟨hq, hr⟩⟩⟩
      · exact ⟨q₂, Or.inl ⟨⟨q₁, Or.inl ⟨hp, hq⟩⟩, hr⟩⟩
      · exact ⟨q₂, Or.inl ⟨⟨q₁, Or.inr ⟨hp, hq⟩⟩, hr⟩⟩
      · exact ⟨q₂, Or.inr ⟨⟨q₁, hp, hq⟩, hr⟩⟩

/-- Transition profile of a finite word `u` with respect to an `NBW` `A`. -/
def wordProfile {α : Type} (A : NBW α) : List α → BuchiProfile A.states
  | [] => profileOne A
  | a :: u => profileMul (profileChar A a) (wordProfile A u)

/-- `(wordProfile A u).reach q q' = true` iff `A.FinRun u q q'`. -/
theorem wordProfile_reach_iff {α : Type} (A : NBW α) (u : List α) (q q' : Fin A.states) :
    (wordProfile A u).reach q q' = true ↔ A.FinRun u q q' := by
  induction u generalizing q with
  | nil => simp [wordProfile, profileOne]
  | cons a u ih =>
    simp only [wordProfile, profileMul_reach_iff, profileChar, ih, NBW.FinRun]

/-- `(wordProfile A u).hit q q' = true` iff `A.FinRunHit u q q'`. -/
theorem wordProfile_hit_iff {α : Type} (A : NBW α) (u : List α) (q q' : Fin A.states) :
    (wordProfile A u).hit q q' = true ↔ A.FinRunHit u q q' := by
  induction u generalizing q with
  | nil => simp [wordProfile, profileOne]
  | cons a u ih =>
    simp only [wordProfile, profileMul_hit_iff, profileChar, wordProfile_reach_iff, ih,
      Bool.and_eq_true, Bool.or_eq_true, NBW.FinRunHit]
    constructor
    · rintro ⟨q₁, ⟨⟨hs, hq | hq₁⟩, hr⟩ | ⟨hs, hh⟩⟩
      · exact ⟨q₁, hs, Or.inl ⟨hq, hr⟩⟩
      · exact ⟨q₁, hs, Or.inr (hr.toFinRunHit_of_accept_start hq₁)⟩
      · exact ⟨q₁, hs, Or.inr hh⟩
    · rintro ⟨q₁, hs, ⟨hq, hr⟩ | hh⟩
      · exact ⟨q₁, Or.inl ⟨⟨hs, Or.inl hq⟩, hr⟩⟩
      · exact ⟨q₁, Or.inr ⟨hs, hh⟩⟩

/-- `wordProfile A` on a singleton word `[a]` equals `profileChar A a`. -/
@[simp] theorem wordProfile_singleton {α : Type} (A : NBW α) (a : α) :
    wordProfile A [a] = profileChar A a := by
  apply BuchiProfile.ext
  · intro q q'; apply Bool.eq_iff_iff.mpr
    simp [wordProfile_reach_iff, profileChar]
  · intro q q'; apply Bool.eq_iff_iff.mpr
    simp [wordProfile_hit_iff, profileChar, Bool.and_eq_true, Bool.or_eq_true]

/-- `wordProfile A` is a monoid homomorphism from `(List α, ++)` to `(BuchiProfile A.states, profileMul)`. -/
theorem wordProfile_append {α : Type} (A : NBW α) (u v : List α) :
    wordProfile A (u ++ v) = profileMul (wordProfile A u) (wordProfile A v) := by
  apply BuchiProfile.ext
  · intro q q₂
    apply Bool.eq_iff_iff.mpr
    simp only [wordProfile_reach_iff, profileMul_reach_iff, A.finRun_append]
  · intro q q₂
    apply Bool.eq_iff_iff.mpr
    simp only [wordProfile_hit_iff, profileMul_hit_iff, A.finRunHit_append, wordProfile_reach_iff]

/-- `profileOne A` is a left identity on `wordProfile A u`. -/
theorem profileMul_one_left {α : Type} (A : NBW α) (u : List α) :
    profileMul (profileOne A) (wordProfile A u) = wordProfile A u := by
  simpa [wordProfile] using (wordProfile_append A [] u).symm

/-- `profileOne A` is a right identity on `wordProfile A u`. -/
theorem profileMul_one_right {α : Type} (A : NBW α) (u : List α) :
    profileMul (wordProfile A u) (profileOne A) = wordProfile A u := by
  simpa [wordProfile] using (wordProfile_append A u []).symm

/-- Büchi's finite-index equivalence relation `u ∼_A v` on finite words. -/
def buchiCongruence {α : Type} (A : NBW α) (u v : List α) : Prop :=
  wordProfile A u = wordProfile A v

/-- `buchiCongruence A` is a two-sided congruence with respect to word concatenation. -/
theorem buchiCongruence_two_sided {α : Type} (A : NBW α) {u v : List α}
    (h : buchiCongruence A u v) (w₁ w₂ : List α) :
    buchiCongruence A (w₁ ++ u ++ w₂) (w₁ ++ v ++ w₂) := by
  unfold buchiCongruence at h ⊢
  simp only [wordProfile_append, h]

/-- The finite-word language of all words with Büchi transition profile `P`. -/
def profileLang {α : Type} (A : NBW α) (P : BuchiProfile A.states) : Language α :=
  { u | wordProfile A u = P }

/-- Deterministic finite automaton over `BuchiProfile A.states` computing `wordProfile A u`. -/
def profileDFA {α : Type} (A : NBW α) (P : BuchiProfile A.states) :
    DFA α (BuchiProfile A.states) where
  step X a := profileMul X (profileChar A a)
  start := profileOne A
  accept := { P }

/-- Evaluating `profileDFA A P` from `profileOne A` on `u` equals `wordProfile A u`. -/
theorem profileDFA_eval {α : Type} (A : NBW α) (P : BuchiProfile A.states) (u : List α) :
    (profileDFA A P).eval u = wordProfile A u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    rw [DFA.eval_append_singleton, ih, profileDFA, wordProfile_append, wordProfile_singleton]

/-- Every Büchi congruence class `profileLang A P` is a regular language. -/
theorem profileLang_isRegular {α : Type} (A : NBW α) (P : BuchiProfile A.states) :
    Language.IsRegular (profileLang A P) := by
  refine ⟨BuchiProfile A.states, inferInstance, profileDFA A P, ?_⟩
  ext u
  change (profileDFA A P).eval u ∈ ({ P } : Set (BuchiProfile A.states)) ↔ wordProfile A u = P
  rw [profileDFA_eval]
  rfl

/-! ## Section 3: Büchi Saturation, Idempotent Criterion, and Ramsey Decomposition -/

/-- **Büchi Saturation Lemma (`buchi62_congruence_saturation`):** For any transition profiles `P, Q`,
the `ω`-language `U_P · V_Q^ω` is saturated with respect to `A.lang`: either all words in
`U_P · V_Q^ω` are accepted by `A`, or none are. -/
theorem buchi62_congruence_saturation {α : Type} (A : NBW α)
    (P Q : BuchiProfile A.states) {w₁ w₂ : OmegaWord α}
    (hw₁ : w₁ ∈ langAppendOmega (profileLang A P) (omegaPowerLang (profileLang A Q)))
    (hw₂ : w₂ ∈ langAppendOmega (profileLang A P) (omegaPowerLang (profileLang A Q))) :
    w₁ ∈ A.lang ↔ w₂ ∈ A.lang := by
  have transfer : ∀ {x y : OmegaWord α},
      x ∈ langAppendOmega (profileLang A P) (omegaPowerLang (profileLang A Q)) →
      y ∈ langAppendOmega (profileLang A P) (omegaPowerLang (profileLang A Q)) →
      x ∈ A.lang → y ∈ A.lang := by
    intro x y hx hy hacc
    obtain ⟨ux, hux, x', ⟨fx, hfx0, hfx_mono, hfxs⟩, rfl⟩ := hx
    obtain ⟨uy, huy, y', ⟨fy, hfy0, hfy_mono, hfys⟩, rfl⟩ := hy
    change wordProfile A ux = P at hux
    change wordProfile A uy = P at huy
    obtain ⟨r, hr, hracc⟩ := hacc
    let gx : ℕ → ℕ := fun k => ux.length + fx k
    let gy : ℕ → ℕ := fun k => uy.length + fy k
    have hgx_mono : StrictMono gx := fun a b hab => Nat.add_lt_add_left (hfx_mono hab) ux.length
    have hgy_mono : StrictMono gy := fun a b hab => Nat.add_lt_add_left (hfy_mono hab) uy.length
    have hgx0 : gx 0 = ux.length := by simp [gx, hfx0]
    have hgy0 : gy 0 = uy.length := by simp [gy, hfy0]
    have hslice_x : ∀ k, wordProfile A (sliceOmega (gx k) (gx (k + 1)) (ux ++ω x')) = Q := by
      intro k
      have hd : sliceOmega (fx k) (fx (k + 1)) x' = sliceOmega (gx k) (gx (k + 1)) (ux ++ω x') := by
        conv_lhs => rw [← dropOmega_appendOmega ux x']
        rw [sliceOmega_dropOmega]
      rw [← hd]
      exact hfxs k
    have hslice_y : ∀ k, wordProfile A (sliceOmega (gy k) (gy (k + 1)) (uy ++ω y')) = Q := by
      intro k
      have hd : sliceOmega (fy k) (fy (k + 1)) y' = sliceOmega (gy k) (gy (k + 1)) (uy ++ω y') := by
        conv_lhs => rw [← dropOmega_appendOmega uy y']
        rw [sliceOmega_dropOmega]
      rw [← hd]
      exact hfys k
    refine A.accepts_of_slice_runs gy hgy_mono (fun k => r (gx k)) (r 0) hr.1 ?_ ?_ ?_
    · rw [hgy0, takeOmega_appendOmega, ← wordProfile_reach_iff, huy, ← hux, wordProfile_reach_iff]
      have hrun := hr.finRun_slice (Nat.zero_le (gx 0))
      rw [sliceOmega_zero] at hrun
      simpa [hgx0] using hrun
    · intro k
      rw [← wordProfile_reach_iff, hslice_y k, ← hslice_x k, wordProfile_reach_iff]
      exact hr.finRun_slice (hgx_mono (Nat.lt_succ_self k)).le
    · intro N
      obtain ⟨t, ht, htacc⟩ := hracc (gx N)
      have hex_gt : ∃ m, t < gx m := ⟨t + 1, by
        have := strictMono_id_le hgx_mono (t + 1); omega⟩
      let m := Nat.find hex_gt
      have hm_gt : t < gx m := Nat.find_spec hex_gt
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0] at hm_gt
        have := hgx_mono.monotone (Nat.zero_le N)
        omega
      let k := m - 1
      have hgk_le : gx k ≤ t := by
        have hnot := Nat.find_min hex_gt (show k < m by omega)
        omega
      have ht_lt : t < gx (k + 1) := by
        have : k + 1 = m := by omega
        rwa [this]
      have hk_ge : N ≤ k := by
        by_contra hlt
        have hle : k + 1 ≤ N := by omega
        have := hgx_mono.monotone hle
        omega
      refine ⟨k, hk_ge, ?_⟩
      dsimp only
      rw [← wordProfile_hit_iff, hslice_y k, ← hslice_x k, wordProfile_hit_iff]
      exact hr.finRunHit_slice hgk_le (Nat.le_of_lt ht_lt) htacc
  exact ⟨transfer hw₁ hw₂, transfer hw₂ hw₁⟩

/-- Computable algebraic criterion deciding whether an idempotent profile pair `(P, Q)` (`Q * Q = Q`)
yields words accepted by `A`: there exist a start state `q₀` and a state `q` with `(P * Q).reach q₀ q`
and `Q.hit q q`. -/
def LinkedPair {α : Type} (A : NBW α) (P Q : BuchiProfile A.states) : Bool :=
  (List.finRange A.states).any fun q₀ =>
    A.start q₀ &&
    (List.finRange A.states).any fun q =>
      (profileMul P Q).reach q₀ q && Q.hit q q

/-- Propositional unfolding of `LinkedPair A P Q = true`. -/
theorem linkedPair_iff {α : Type} (A : NBW α) (P Q : BuchiProfile A.states) :
    LinkedPair A P Q = true ↔
      ∃ q₀ q : Fin A.states, A.start q₀ = true ∧ (profileMul P Q).reach q₀ q = true ∧
        Q.hit q q = true := by
  simp [LinkedPair]

/-- **Idempotent Membership Characterization (`mem_lang_iff_linkedPair`):** Whenever `Q` is
idempotent (`Q * Q = Q`) and `w ∈ U_P · V_Q^ω`, we have `w ∈ A.lang ↔ LinkedPair A P Q = true`. -/
theorem mem_lang_iff_linkedPair {α : Type} (A : NBW α) {P Q : BuchiProfile A.states}
    (hidem : profileMul Q Q = Q) {w : OmegaWord α}
    (hw : w ∈ langAppendOmega (profileLang A P) (omegaPowerLang (profileLang A Q))) :
    w ∈ A.lang ↔ LinkedPair A P Q = true := by
  obtain ⟨u, hu, w', ⟨f, hf0, hf_mono, hfv⟩, rfl⟩ := hw
  change wordProfile A u = P at hu
  let g : ℕ → ℕ := fun k => u.length + f k
  have hg_mono : StrictMono g := fun a b hab => Nat.add_lt_add_left (hf_mono hab) u.length
  have hg0 : g 0 = u.length := by simp [g, hf0]
  have hsegQ : ∀ k, wordProfile A (sliceOmega (g k) (g (k + 1)) (u ++ω w')) = Q := by
    intro k
    have hd : sliceOmega (f k) (f (k + 1)) w' = sliceOmega (g k) (g (k + 1)) (u ++ω w') := by
      conv_lhs => rw [← dropOmega_appendOmega u w']
      rw [sliceOmega_dropOmega]
    rw [← hd]
    exact hfv k
  have hspanQ : ∀ a b, a < b → wordProfile A (sliceOmega (g a) (g b) (u ++ω w')) = Q := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hab)
    induction d with
    | zero => exact hsegQ a
    | succ d ih =>
      have h1 : g a ≤ g (a + 1 + d) := hg_mono.monotone (by omega)
      have h2 : g (a + 1 + d) ≤ g (a + 1 + (d + 1)) := hg_mono.monotone (by omega)
      rw [← sliceOmega_append h1 h2, wordProfile_append, ih (by omega),
        show a + 1 + (d + 1) = (a + 1 + d) + 1 by omega, hsegQ, hidem]
  rw [linkedPair_iff]
  constructor
  · rintro ⟨r, hr, hracc⟩
    have hinfTrue : InfOften (fun _ : ℕ => True) := fun N => ⟨N, le_refl _, trivial⟩
    obtain ⟨q, hqInf⟩ := exists_infOften_eq_of_fintype hinfTrue (fun k => r (g (k + 1)))
    obtain ⟨k₁, _, _, hk₁⟩ := hqInf 0
    obtain ⟨t, ht_ge, ht_acc⟩ := hracc (g (k₁ + 1))
    obtain ⟨k₂, hk₂_ge, _, hk₂⟩ := hqInf (t + 1)
    have hlt12 : k₁ + 1 < k₂ + 1 := by
      have ht_le : t + 1 ≤ g (k₂ + 1) := le_trans (by omega) (strictMono_id_le hg_mono (k₂ + 1))
      have hlt_g : g (k₁ + 1) < g (k₂ + 1) := by omega
      exact hg_mono.lt_iff_lt.mp hlt_g
    have ht_le2 : t ≤ g (k₂ + 1) := le_trans (by omega) (strictMono_id_le hg_mono (k₂ + 1))
    refine ⟨r 0, q, hr.1, ?_, ?_⟩
    · have hpref_prof : wordProfile A (sliceOmega 0 (g (k₁ + 1)) (u ++ω w')) = profileMul P Q := by
        have hsp : sliceOmega 0 (g 0) (u ++ω w') = u := by
          rw [sliceOmega_zero, hg0, takeOmega_appendOmega]
        rw [← sliceOmega_append (Nat.zero_le (g 0)) (hg_mono.monotone (Nat.zero_le _)),
          wordProfile_append, hsp, hu, hspanQ 0 (k₁ + 1) (Nat.zero_lt_succ k₁)]
      rw [← hpref_prof, wordProfile_reach_iff]
      simpa [hk₁] using hr.finRun_slice (Nat.zero_le (g (k₁ + 1)))
    · rw [← hspanQ (k₁ + 1) (k₂ + 1) hlt12, wordProfile_hit_iff]
      simpa [hk₁, hk₂] using hr.finRunHit_slice ht_ge ht_le2 ht_acc
  · rintro ⟨q₀, q, hq₀, hreach, hhit⟩
    let g' : ℕ → ℕ := fun k => g (k + 1)
    have hg'_mono : StrictMono g' := fun a b hab => hg_mono (Nat.add_lt_add_right hab 1)
    refine A.accepts_of_slice_runs g' hg'_mono (fun _ => q) q₀ hq₀ ?_ ?_ ?_
    · have hsp : sliceOmega 0 (g 0) (u ++ω w') = u := by
        rw [sliceOmega_zero, hg0, takeOmega_appendOmega]
      change A.FinRun (takeOmega (g 1) (u ++ω w')) q₀ q
      rw [← sliceOmega_zero, ← sliceOmega_append (Nat.zero_le (g 0)) (hg_mono (Nat.zero_lt_one)).le,
        ← wordProfile_reach_iff, wordProfile_append, hsp, hu, hsegQ 0]
      exact hreach
    · intro k
      have hhk : A.FinRunHit (sliceOmega (g' k) (g' (k + 1)) (u ++ω w')) q q := by
        rw [← wordProfile_hit_iff, hsegQ (k + 1)]
        exact hhit
      exact hhk.toFinRun
    · intro N
      refine ⟨N, le_refl _, ?_⟩
      change A.FinRunHit (sliceOmega (g (N + 1)) (g (N + 2)) (u ++ω w')) q q
      rw [← wordProfile_hit_iff, hsegQ (N + 1)]
      exact hhit

/-- **Ramsey Profile Covering Lemma (`ramsey_profile_decomp`):** Every `ω`-word `w` falls in
`U_P · V_Q^ω` for some profile `P` and idempotent profile `Q` (`Q * Q = Q`). -/
theorem ramsey_profile_decomp {α : Type} (A : NBW α) (w : OmegaWord α) :
    ∃ P Q : BuchiProfile A.states, profileMul Q Q = Q ∧
      w ∈ langAppendOmega (profileLang A P) (omegaPowerLang (profileLang A Q)) := by
  let c : ℕ → ℕ → BuchiProfile A.states := fun i j => wordProfile A (sliceOmega i j w)
  obtain ⟨Q, k, hk_mono, hk_col⟩ := buchi62_infinite_ramsey_pairs c
  have hidem : profileMul Q Q = Q := by
    have h01 : c (k 0) (k 1) = Q := hk_col 0 1 (by omega)
    have h12 : c (k 1) (k 2) = Q := hk_col 1 2 (by omega)
    have h02 : c (k 0) (k 2) = Q := hk_col 0 2 (by omega)
    calc profileMul Q Q
        = profileMul (c (k 0) (k 1)) (c (k 1) (k 2)) := by rw [h01, h12]
      _ = wordProfile A (sliceOmega (k 0) (k 1) w ++ sliceOmega (k 1) (k 2) w) := by
            rw [← wordProfile_append]
      _ = c (k 0) (k 2) := by
            rw [sliceOmega_append (hk_mono (by omega)).le (hk_mono (by omega)).le]
      _ = Q := h02
  let P := wordProfile A (takeOmega (k 0) w)
  refine ⟨P, Q, hidem, takeOmega (k 0) w, rfl, dropOmega (k 0) w, ?_,
    (takeOmega_appendOmega_dropOmega (k 0) w).symm⟩
  refine ⟨fun m => k m - k 0, by simp, ?_, fun m => ?_⟩
  · intro a b hab
    have h1 := hk_mono.monotone (Nat.zero_le a)
    have h2 := hk_mono hab
    dsimp only
    omega
  · rw [sliceOmega_dropOmega]
    have h1 : k 0 + (k m - k 0) = k m := by
      have := hk_mono.monotone (Nat.zero_le m); omega
    have h2 : k 0 + (k (m + 1) - k 0) = k (m + 1) := by
      have := hk_mono.monotone (Nat.zero_le (m + 1)); omega
    rw [h1, h2]
    exact hk_col m (m + 1) (Nat.lt_succ_self m)

/-- **Ramsey Decomposition of the Complement Language (`compl_lang_eq_iUnion_unlinked`):**
`(A.lang)ᶜ` is the exact union of `U_P · V_Q^ω` over all pairs `(P, Q)` with `Q` idempotent and
`LinkedPair A P Q = false`. -/
theorem compl_lang_eq_iUnion_unlinked {α : Type} (A : NBW α) :
    (A.lang)ᶜ = ⋃ (P : BuchiProfile A.states) (Q : BuchiProfile A.states)
      (_ : profileMul Q Q = Q) (_ : LinkedPair A P Q = false),
      langAppendOmega (profileLang A P) (omegaPowerLang (profileLang A Q)) := by
  ext w
  simp only [Set.mem_compl_iff, Set.mem_iUnion]
  constructor
  · intro hnot
    obtain ⟨P, Q, hidem, hw⟩ := ramsey_profile_decomp A w
    refine ⟨P, Q, hidem, ?_, hw⟩
    cases hlp : LinkedPair A P Q
    · rfl
    · exact False.elim (hnot ((mem_lang_iff_linkedPair A hidem hw).mpr hlp))
  · rintro ⟨P, Q, hidem, hfalse, hw⟩ hmem
    have htrue := (mem_lang_iff_linkedPair A hidem hw).mp hmem
    rw [hfalse] at htrue
    cases htrue

/-! ## Section 4: Computable Reachable Monoid & Constructive `NBW` Complementation -/

/-- Computable finite enumeration of an alphabet `α`, avoiding noncomputable `Finset.toList` in
executable Büchi complementation and `S1S` decision procedures. -/
class FinAlpha (α : Type) where
  -- Exhaustive list of all elements of `α`.
  elems : List α
  -- Completeness proof that every `a : α` appears in `elems`.
  complete : ∀ a : α, a ∈ elems

/-- `FinAlpha` instance for `Bool`. -/
instance instFinAlphaBool : FinAlpha Bool where
  elems := [false, true]
  complete := fun b => by cases b <;> simp

/-- `FinAlpha` instance for `Fin n`. -/
instance instFinAlphaFin (n : ℕ) : FinAlpha (Fin n) where
  elems := List.finRange n
  complete := fun i => List.mem_finRange i

/-- `FinAlpha` instance for product alphabets `α × β`. -/
instance instFinAlphaProd {α β : Type} [FinAlpha α] [FinAlpha β] : FinAlpha (α × β) where
  elems := FinAlpha.elems.flatMap fun a => FinAlpha.elems.map fun b => (a, b)
  complete := fun ⟨a, b⟩ => by
    simp only [List.mem_flatMap, List.mem_map]
    exact ⟨a, FinAlpha.complete a, b, FinAlpha.complete b, rfl⟩

/-- `FinAlpha` instance for Boolean tracks `Fin k → Bool`. -/
def allBoolVec : (k : ℕ) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 =>
      (allBoolVec k).map (Fin.cons false) ++ (allBoolVec k).map (Fin.cons true)

/-- Every vector `v : Fin k → Bool` belongs to `allBoolVec k`. -/
theorem mem_allBoolVec : ∀ (k : ℕ) (v : Fin k → Bool), v ∈ allBoolVec k
  | 0, v => by
    simp only [allBoolVec, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | k + 1, v => by
    have hv : v = Fin.cons (v 0) (Fin.tail v) := (Fin.cons_self_tail v).symm
    rw [hv]
    simp only [allBoolVec, List.mem_append, List.mem_map]
    cases v 0
    · left; exact ⟨Fin.tail v, mem_allBoolVec k _, rfl⟩
    · right; exact ⟨Fin.tail v, mem_allBoolVec k _, rfl⟩

/-- Computable `FinAlpha` instance for `Fin k → Bool`. -/
instance instFinAlphaFinBool (k : ℕ) : FinAlpha (Fin k → Bool) where
  elems := allBoolVec k
  complete := mem_allBoolVec k

/-- Classical `FinAlpha` instance for any `[Fintype α]`. -/
@[implicit_reducible] noncomputable def finAlphaOfFintype (α : Type) [Fintype α] : FinAlpha α where
  elems := (Finset.univ : Finset α).toList
  complete := fun a => Finset.mem_toList.mpr (Finset.mem_univ a)

/-- One right-multiplication expansion step on a list of Büchi profiles. -/
def stepReachProfiles {α : Type} (A : NBW α) (letters : List α)
    (S : List (BuchiProfile A.states)) : List (BuchiProfile A.states) :=
  (S ++ S.flatMap fun P => letters.map fun a => profileMul P (profileChar A a)).dedup

/-- Bounded fixed-point closure iterating `step` until no new profiles are discovered. -/
def closeProfiles {P : Type} (step : List P → List P) : ℕ → List P → List P
  | 0, s => s
  | fuel + 1, s =>
      let s' := step s
      if s'.length ≤ s.length then s else closeProfiles step fuel s'

/-- Every element of `s` remains in `stepReachProfiles A letters s`. -/
theorem subset_stepReachProfiles {α : Type} (A : NBW α) (letters : List α)
    (s : List (BuchiProfile A.states)) : s ⊆ stepReachProfiles A letters s := by
  intro x hx
  simp only [stepReachProfiles, List.mem_dedup, List.mem_append]
  exact Or.inl hx

/-- `stepReachProfiles` preserves duplicate-freeness. -/
theorem nodup_stepReachProfiles {α : Type} (A : NBW α) (letters : List α)
    (s : List (BuchiProfile A.states)) : (stepReachProfiles A letters s).Nodup :=
  List.nodup_dedup _

/-- A duplicate-free list over a `Fintype` has length at most `Fintype.card`. -/
theorem length_le_card_of_nodup {P : Type} [Fintype P] [DecidableEq P] {s : List P}
    (hs : s.Nodup) : s.length ≤ Fintype.card P := by
  have h1 : s.toFinset.card = s.length := List.toFinset_card_of_nodup hs
  rw [← h1]
  exact Finset.card_le_univ _

/-- If `s` and `s'` are duplicate-free, `s ⊆ s'`, and `s'.length ≤ s.length`, then `s' ⊆ s`. -/
theorem subset_of_nodup_length_le {P : Type} [DecidableEq P] {s s' : List P}
    (hs : s.Nodup) (hs' : s'.Nodup) (hsub : s ⊆ s') (hlen : s'.length ≤ s.length) :
    s' ⊆ s := by
  have hsub_fs : s.toFinset ⊆ s'.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx))
  have hcard : s'.toFinset.card ≤ s.toFinset.card := by
    rw [List.toFinset_card_of_nodup hs, List.toFinset_card_of_nodup hs']
    exact hlen
  have heq : s.toFinset = s'.toFinset := Finset.eq_of_subset_of_card_le hsub_fs hcard
  intro x hx
  have : x ∈ s.toFinset := by rw [heq]; exact List.mem_toFinset.mpr hx
  exact List.mem_toFinset.mp this

/-- `closeProfiles` preserves inclusion of initial elements and reaches a fixed point whenever
`Fintype.card P - s.length ≤ fuel`. -/
theorem closeProfiles_spec {P : Type} [Fintype P] [DecidableEq P] (step : List P → List P)
    (hsub : ∀ s, s ⊆ step s) (hnodup : ∀ s, (step s).Nodup) :
    ∀ (fuel : ℕ) (s : List P), s.Nodup → Fintype.card P - s.length ≤ fuel →
      s ⊆ closeProfiles step fuel s ∧
      (closeProfiles step fuel s).Nodup ∧
      step (closeProfiles step fuel s) ⊆ closeProfiles step fuel s := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hs hfuel
    have hcard : s.length ≤ Fintype.card P := length_le_card_of_nodup hs
    have hcard' : (step s).length ≤ Fintype.card P := length_le_card_of_nodup (hnodup s)
    have hlen : (step s).length ≤ s.length := by omega
    exact ⟨List.Subset.refl _, hs, subset_of_nodup_length_le hs (hnodup s) (hsub s) hlen⟩
  | succ fuel ih =>
    intro s hs hfuel
    dsimp only [closeProfiles]
    split_ifs with hlen
    · exact ⟨List.Subset.refl _, hs, subset_of_nodup_length_le hs (hnodup s) (hsub s) hlen⟩
    · have hlt : s.length < (step s).length := by omega
      have hfuel' : Fintype.card P - (step s).length ≤ fuel := by omega
      obtain ⟨h1, h2, h3⟩ := ih (step s) (hnodup s) hfuel'
      exact ⟨fun x hx => h1 (hsub s hx), h2, h3⟩

/-- Computable list of all transition profiles reachable from `profileOne A` by finite words over
`α`. -/
def reachableProfiles {α : Type} [FinAlpha α] (A : NBW α) : List (BuchiProfile A.states) :=
  closeProfiles (stepReachProfiles A FinAlpha.elems) (2 ^ (2 * A.states * A.states)) [profileOne A]

/-- `reachableProfiles A` is duplicate-free. -/
theorem reachableProfiles_nodup {α : Type} [FinAlpha α] (A : NBW α) :
    (reachableProfiles A).Nodup := by
  have hfuel : Fintype.card (BuchiProfile A.states) - ([profileOne A]).length ≤
      2 ^ (2 * A.states * A.states) := by
    rw [buchiProfile_card]; simp
  exact (closeProfiles_spec (stepReachProfiles A FinAlpha.elems)
    (subset_stepReachProfiles A FinAlpha.elems)
    (nodup_stepReachProfiles A FinAlpha.elems) _ [profileOne A]
    (List.nodup_singleton _) hfuel).2.1

/-- `profileOne A` lies in `reachableProfiles A`. -/
theorem profileOne_mem_reachableProfiles {α : Type} [FinAlpha α] (A : NBW α) :
    profileOne A ∈ reachableProfiles A := by
  have hfuel : Fintype.card (BuchiProfile A.states) - ([profileOne A]).length ≤
      2 ^ (2 * A.states * A.states) := by
    rw [buchiProfile_card]; simp
  have hsub := (closeProfiles_spec (stepReachProfiles A FinAlpha.elems)
    (subset_stepReachProfiles A FinAlpha.elems)
    (nodup_stepReachProfiles A FinAlpha.elems) _ [profileOne A]
    (List.nodup_singleton _) hfuel).1
  exact hsub (List.mem_singleton_self _)

/-- `reachableProfiles A` is closed under right-multiplication by `profileChar A a`. -/
theorem profileMul_char_mem_reachableProfiles {α : Type} [FinAlpha α] (A : NBW α)
    {P : BuchiProfile A.states} (hP : P ∈ reachableProfiles A) (a : α) :
    profileMul P (profileChar A a) ∈ reachableProfiles A := by
  have hfuel : Fintype.card (BuchiProfile A.states) - ([profileOne A]).length ≤
      2 ^ (2 * A.states * A.states) := by
    rw [buchiProfile_card]; simp
  have hclosed := (closeProfiles_spec (stepReachProfiles A FinAlpha.elems)
    (subset_stepReachProfiles A FinAlpha.elems)
    (nodup_stepReachProfiles A FinAlpha.elems) _ [profileOne A]
    (List.nodup_singleton _) hfuel).2.2
  apply hclosed
  simp only [stepReachProfiles, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map]
  right
  exact ⟨P, hP, a, FinAlpha.complete a, rfl⟩

/-- Every finite word `u : List α` has its Büchi profile in `reachableProfiles A`. -/
theorem wordProfile_mem_reachableProfiles {α : Type} [FinAlpha α] (A : NBW α) (u : List α) :
    wordProfile A u ∈ reachableProfiles A := by
  induction u using List.reverseRecOn with
  | nil => exact profileOne_mem_reachableProfiles A
  | append_singleton u a ih =>
    rw [wordProfile_append, wordProfile_singleton]
    exact profileMul_char_mem_reachableProfiles A ih a

/-- Index lookup in `reachableProfiles A` returning `Fin (reachableProfiles A).length`. -/
def profileIdx {α : Type} [FinAlpha α] (A : NBW α) (P : BuchiProfile A.states) :
    Fin (reachableProfiles A).length :=
  let M := reachableProfiles A
  let idx := M.idxOf P
  if h : idx < M.length then ⟨idx, h⟩
  else ⟨0, List.length_pos_of_mem (profileOne_mem_reachableProfiles A)⟩

/-- Indexing `reachableProfiles A` at `profileIdx A P` recovers `P` whenever
`P ∈ reachableProfiles A`. -/
theorem reachableProfiles_get_profileIdx {α : Type} [FinAlpha α] (A : NBW α)
    {P : BuchiProfile A.states} (hP : P ∈ reachableProfiles A) :
    (reachableProfiles A)[profileIdx A P] = P := by
  have hlt : (reachableProfiles A).idxOf P < (reachableProfiles A).length :=
    List.idxOf_lt_length_iff.mpr hP
  simp only [profileIdx, hlt, ↓reduceDIte]
  exact List.getElem_idxOf hlt

/-- Deterministic transition function of the reachable profile-monoid DFA on
`Fin (reachableProfiles A).length`. -/
def reachProfileStep {α : Type} [FinAlpha α] (A : NBW α)
    (i : Fin (reachableProfiles A).length) (a : α) : Fin (reachableProfiles A).length :=
  profileIdx A (profileMul (reachableProfiles A)[i] (profileChar A a))

/-- Start state of the reachable profile-monoid DFA. -/
def reachProfileStart {α : Type} [FinAlpha α] (A : NBW α) : Fin (reachableProfiles A).length :=
  profileIdx A (profileOne A)

/-- Evaluating `reachProfileStep A` from `reachProfileStart A` on `u` yields `wordProfile A u`. -/
theorem reachableProfiles_get_evalFinDFA {α : Type} [FinAlpha α] (A : NBW α) (u : List α) :
    (reachableProfiles A)[evalFinDFA (reachProfileStep A) (reachProfileStart A) u] =
      wordProfile A u := by
  induction u using List.reverseRecOn with
  | nil =>
    simp only [evalFinDFA, reachProfileStart]
    exact reachableProfiles_get_profileIdx A (profileOne_mem_reachableProfiles A)
  | append_singleton u a ih =>
    have hstep : evalFinDFA (reachProfileStep A) (reachProfileStart A) (u ++ [a]) =
        reachProfileStep A (evalFinDFA (reachProfileStep A) (reachProfileStart A) u) a :=
      evalFinDFA_append_singleton (reachProfileStep A) (reachProfileStart A) u a
    have hmem : profileMul (wordProfile A u) (profileChar A a) ∈ reachableProfiles A :=
      profileMul_char_mem_reachableProfiles A (wordProfile_mem_reachableProfiles A u) a
    calc (reachableProfiles A)[evalFinDFA (reachProfileStep A) (reachProfileStart A) (u ++ [a])]
        = (reachableProfiles A)[reachProfileStep A
            (evalFinDFA (reachProfileStep A) (reachProfileStart A) u) a] := by
              congr 1
      _ = (reachableProfiles A)[profileIdx A (profileMul (wordProfile A u) (profileChar A a))] := by
            simp only [reachProfileStep, ih]
      _ = profileMul (wordProfile A u) (profileChar A a) :=
            reachableProfiles_get_profileIdx A hmem
      _ = wordProfile A (u ++ [a]) := by rw [wordProfile_append, wordProfile_singleton]

/-- Component `NBW` for a single idempotent profile `Q`: recognizes
`⋃_{P : ¬LinkedPair A P Q} U_P · V_Q^ω` using `nbwOfDFAs` on `reachableProfiles A`. -/
def nbwForIdem {α : Type} [FinAlpha α] (A : NBW α) (Q : BuchiProfile A.states) : NBW α :=
  nbwOfDFAs
    (reachProfileStep A) (reachProfileStart A)
      (fun i => !(LinkedPair A (reachableProfiles A)[i] Q))
    (reachProfileStep A) (reachProfileStart A)
      (fun i => decide ((reachableProfiles A)[i] = Q))

/-- Exact language recognized by `nbwForIdem A Q`. -/
theorem nbwForIdem_lang {α : Type} [FinAlpha α] (A : NBW α) (Q : BuchiProfile A.states) :
    (nbwForIdem A Q).lang =
      langAppendOmega { u | LinkedPair A (wordProfile A u) Q = false }
        (omegaPowerLang (profileLang A Q)) := by
  unfold nbwForIdem
  rw [nbwOfDFAs_lang]
  congr 1
  · ext u
    simp only [reachableProfiles_get_evalFinDFA, Bool.not_eq_true']
  · congr 1
    ext v
    simp only [reachableProfiles_get_evalFinDFA, decide_eq_true_eq]
    rfl

/-- List of reachable idempotent profiles of `A`. -/
def reachableIdempotents {α : Type} [FinAlpha α] (A : NBW α) : List (BuchiProfile A.states) :=
  (reachableProfiles A).filter fun Q => decide (profileMul Q Q = Q)

/-- **Constructive Büchi Complementation (`nbwComplement`):** Explicit computable `NBW`
recognizing `(A.lang)ᶜ` via Ramsey idempotent decomposition over `reachableIdempotents A`. -/
def nbwComplement {α : Type} [FinAlpha α] (A : NBW α) : NBW α :=
  nbwListUnion ((reachableIdempotents A).map (nbwForIdem A))

/-- **Flagship Complementation Theorem (`nbwComplement_lang`):** `(nbwComplement A).lang = (A.lang)ᶜ`. -/
theorem nbwComplement_lang {α : Type} [FinAlpha α] (A : NBW α) :
    (nbwComplement A).lang = (A.lang)ᶜ := by
  unfold nbwComplement
  rw [nbwListUnion_lang]
  ext w
  simp only [Set.mem_iUnion, List.mem_map, Set.mem_compl_iff]
  constructor
  · rintro ⟨B, ⟨Q, hQmem, rfl⟩, hwB⟩ hmem
    have hQidem : profileMul Q Q = Q := by
      simp only [reachableIdempotents, List.mem_filter, decide_eq_true_eq] at hQmem
      exact hQmem.2
    rw [nbwForIdem_lang] at hwB
    obtain ⟨u, hu, w', hw', rfl⟩ := hwB
    change LinkedPair A (wordProfile A u) Q = false at hu
    have hw_in : (u ++ω w') ∈ langAppendOmega (profileLang A (wordProfile A u))
        (omegaPowerLang (profileLang A Q)) :=
      ⟨u, rfl, w', hw', rfl⟩
    have htrue := (mem_lang_iff_linkedPair A hQidem hw_in).mp hmem
    rw [hu] at htrue
    cases htrue
  · intro hnot
    obtain ⟨P, Q, hidem, hw⟩ := ramsey_profile_decomp A w
    obtain ⟨u, hu, w', ⟨f, hf0, hf_mono, hfv⟩, rfl⟩ := hw
    change wordProfile A u = P at hu
    have hQ_reach : Q ∈ reachableProfiles A := by
      have h0 : wordProfile A (sliceOmega (f 0) (f 1) w') = Q := hfv 0
      rw [← h0]
      exact wordProfile_mem_reachableProfiles A _
    have hQ_mem : Q ∈ reachableIdempotents A := by
      simp only [reachableIdempotents, List.mem_filter, decide_eq_true_eq]
      exact ⟨hQ_reach, hidem⟩
    have hfalse : LinkedPair A P Q = false := by
      cases hlp : LinkedPair A P Q
      · rfl
      · exact False.elim (hnot ((mem_lang_iff_linkedPair A hidem
          ⟨u, hu, w', ⟨f, hf0, hf_mono, hfv⟩, rfl⟩).mpr hlp))
    refine ⟨nbwForIdem A Q, ⟨Q, hQ_mem, rfl⟩, ?_⟩
    rw [nbwForIdem_lang]
    refine ⟨u, ?_, w', ⟨f, hf0, hf_mono, hfv⟩, rfl⟩
    change LinkedPair A (wordProfile A u) Q = false
    rwa [hu]

/-- Set difference `NBW` recognizing `A.lang \ B.lang = A.lang ∩ (B.lang)ᶜ`. -/
def nbwDiff {α : Type} [FinAlpha α] (A B : NBW α) : NBW α :=
  nbwInter A (nbwComplement B)

/-- `(nbwDiff A B).lang = A.lang \ B.lang`. -/
theorem nbwDiff_lang {α : Type} [FinAlpha α] (A B : NBW α) :
    (nbwDiff A B).lang = A.lang \ B.lang := by
  unfold nbwDiff
  rw [nbwInter_lang, nbwComplement_lang, Set.sdiff_eq]

/-- **Büchi (`1962`) Complementation Theorem (`buchi62_nbw_complement`):** Over any finite alphabet
`[Fintype α]`, `NBW`-recognizable `ω`-languages are closed under complementation. -/
theorem buchi62_nbw_complement {α : Type} [Fintype α] {L : OmegaLang α}
    (hL : IsNBWRecognizable L) : IsNBWRecognizable Lᶜ := by
  let _ : FinAlpha α := finAlphaOfFintype α
  obtain ⟨A, rfl⟩ := hL
  exact ⟨nbwComplement A, nbwComplement_lang A⟩

/-- **Full Boolean Algebra Closure of `NBW` (`buchi62_nbw_boolean_closure`):** Over any finite
alphabet `[Fintype α]`, the class of `NBW`-recognizable (`ω`-regular) languages is closed under
union, intersection, complement, and set difference. -/
theorem buchi62_nbw_boolean_closure {α : Type} [Fintype α] {L₁ L₂ : OmegaLang α}
    (h₁ : IsNBWRecognizable L₁) (h₂ : IsNBWRecognizable L₂) :
    IsNBWRecognizable (L₁ ∪ L₂) ∧
    IsNBWRecognizable (L₁ ∩ L₂) ∧
    IsNBWRecognizable L₁ᶜ ∧
    IsNBWRecognizable (L₁ \ L₂) := by
  let _ : FinAlpha α := finAlphaOfFintype α
  obtain ⟨A, rfl⟩ := h₁
  obtain ⟨B, rfl⟩ := h₂
  exact ⟨⟨nbwUnion A B, nbwUnion_lang A B⟩,
         ⟨nbwInter A B, nbwInter_lang A B⟩,
         ⟨nbwComplement A, nbwComplement_lang A⟩,
         ⟨nbwDiff A B, nbwDiff_lang A B⟩⟩

end PNP.Buchi62RamseyComplementationCore
