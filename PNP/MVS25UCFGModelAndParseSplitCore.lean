/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.Language
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Relation
import Mathlib.Tactic.Ring
import PNP.Earley70ChartItemsCore
import PNP.Earley70CompletenessAndSoundnessCore
import PNP.Earley70CubicAndUnambiguousBoundsTheorem

/-!
# Mengel-Vinall-Smeeth (2025) uCFG Model, Unambiguous CNF Conversion, and Parse Splitting

This module formalizes the grammar model, fixed-length unambiguous Chomsky Normal Form (CNF)
conversion, and balanced rectangle decomposition (Section 2 and Section 3, Proposition 7) of
Stefan Mengel and Harry Vinall-Smeeth, *A Lower Bound on Unambiguous Context Free Grammars
via Communication Complexity* (PODS 2025, `arXiv:2412.03199`, `doi:10.1145/3725225`), anchored
directly on `PNP.Earley70ChartItemsCore` and `PNP.Earley70CubicAndUnambiguousBoundsTheorem`.

## Main Components

1. **Target Language `L_n` and Grammar Measures (`Section 1`):**
   - `mvsLang n`: binary words of length `2 * n` containing two `true` (`a`) symbols at exact
     distance `n`, together with its equivalence to `{(a+b)^k a (a+b)^(n-1) a (a+b)^(n-1-k)}`.
   - `mvsGrammarSize G`: total RHS symbol length `sum_{r in G.rules} |r.rhs|` (MVS25 Def. 2).
   - `IsCNF G`: standard Chomsky Normal Form (`A -> a` or `A -> B C`).
2. **Active Restriction and Observation 9 (`Section 2`):**
   - `activeSubgrammar G`: retains only production rules occurring in some valid parse tree
     rooted at `G.start`, preserving parse trees bijectively and establishing `IsReduced` and
     `AllNTUnambiguous` (via `Earley70.reduced_sentenceUnambiguous_implies_allNT`).
   - `obs9_fixed_length_nt`: every active nonterminal in a fixed-length grammar derives words of
     a unique constant length `ntLen G A`.
3. **Unambiguous Fixed-Length `O(|G|^2)` CNF Normalization (`Section 3`):**
   - Step 1 (`elimEpsCFG`): strips zero-length nonterminals from positive rules with zero rule
     blowup, preserving `L(G)` and `AllNTUnambiguous`.
   - Step 2 (`binarizeCFG`): isolates terminals and binarizes rules of length `>= 3` into a
     right-comb grammar with at most `2 * mvsGrammarSize G` rules and nonterminals.
   - Step 3 (`elimUnitsCFG`): eliminates acyclic unit chains while preserving `SentenceUnambiguous`,
     producing an equivalent CNF grammar `G_cnf` with `mvsGrammarSize G_cnf <= 8 * |G|^2` and
     `lhsCard G_cnf <= 2 * |G|`.
4. **Word Rectangles, Heavy-Child Descent, and Proposition 7 (`Section 4`):**
   - `IsWordRect`, `IsBalancedWordRect`, and the non-CNF 4-child heavy-child failure counterexample.
   - `mvs25_prop7_cnf_rectangle_cover`: every fixed-length CNF grammar `G_cnf` of word length
     `N >= 2` yields a balanced rectangle cover of size `ell <= N * lhsCard G_cnf <= N * |G_cnf|`,
     pairwise disjoint whenever `G_cnf` is `SentenceUnambiguous`.
   - `mvs25_prop7_general_ucfg_rectangle_cover`: composes CNF normalization with Proposition 7 for
     arbitrary unambiguous CFGs accepting a nonempty fixed-length language.
-/

set_option autoImplicit false

namespace PNP.MVS25UCFGModelAndParseSplitCore

open scoped Classical
open PNP.Earley70ChartItemsCore
open PNP.Earley70CompletenessAndSoundnessCore
open PNP.Earley70CubicAndUnambiguousBoundsTheorem

/-- Local alias for `Earley70ChartItemsCore.Symbol` to avoid collision with `Mathlib`'s `Symbol`. -/
abbrev ESym (N T : Type) := PNP.Earley70ChartItemsCore.Symbol N T

/-! ## Section 1: Target Language `L_n`, Grammar Size, and CNF Definitions -/

/-- The Mengel-Vinall-Smeeth binary target language `L_n` (Example 3): words over `Bool`
(`true = a`, `false = b`) of exact length `2 * n` containing two `true` symbols at distance `n`. -/
def mvsLang (n : ℕ) : Language Bool :=
  { w : List Bool |
    w.length = 2 * n ∧ ∃ k : Fin n, w[k.val]? = some true ∧ w[k.val + n]? = some true }

/-- Explicit concatenation characterization of `mvsLang n`, matching
`{(a + b)^k a (a + b)^(n - 1) a (a + b)^(n - 1 - k) | k < n}` from Example 3. -/
theorem mem_mvsLang_iff_decomp {n : ℕ} {w : List Bool} :
    w ∈ mvsLang n ↔
      ∃ (k : ℕ) (_ : k < n) (u v z : List Bool),
        u.length = k ∧ v.length = n - 1 ∧ z.length = n - 1 - k ∧
        w = u ++ [true] ++ v ++ [true] ++ z := by
  constructor
  · rintro ⟨hlen, ⟨k, hklt⟩, hk1, hk2⟩
    refine ⟨k, hklt, w.take k, slice w (k + 1) (k + n), w.drop (k + n + 1), ?_, ?_, ?_, ?_⟩
    · rw [List.length_take]; omega
    · rw [slice_length w (by omega) (by omega)]; omega
    · rw [List.length_drop]; omega
    · have h1 : w.take k ++ [true] = w.take (k + 1) := by
        rw [List.take_add_one, hk1]; rfl
      have h2 : w.take (k + 1) ++ slice w (k + 1) (k + n) = w.take (k + n) :=
        take_append_slice w (by omega)
      have h3 : w.take (k + n) ++ [true] = w.take (k + n + 1) := by
        rw [List.take_add_one, hk2]; rfl
      rw [h1, h2, h3, List.take_append_drop]
  · rintro ⟨k, hklt, u, v, z, hu, hv, hz, rfl⟩
    refine ⟨?_, ⟨k, hklt⟩, ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton, hu, hv, hz]
      omega
    · have heq : u ++ [true] ++ v ++ [true] ++ z = u ++ ([true] ++ (v ++ ([true] ++ z))) := by
        simp [List.append_assoc]
      change (u ++ [true] ++ v ++ [true] ++ z)[k]? = some true
      rw [heq, List.getElem?_append_right (by omega), hu, Nat.sub_self]
      rfl
    · have heq : u ++ [true] ++ v ++ [true] ++ z = (u ++ [true] ++ v) ++ ([true] ++ z) := by
        simp [List.append_assoc]
      have hlen1 : (u ++ [true] ++ v).length = k + n := by
        simp only [List.length_append, List.length_singleton, hu, hv]; omega
      change (u ++ [true] ++ v ++ [true] ++ z)[k + n]? = some true
      rw [heq, List.getElem?_append_right (by omega), hlen1, Nat.sub_self]
      rfl

/-- For every `n >= 1`, `mvsLang n` is nonempty (witnessed by `true^(2 * n)`). -/
theorem mvsLang_nonempty {n : ℕ} (hn : 1 ≤ n) : (mvsLang n).Nonempty := by
  refine ⟨List.replicate (2 * n) true, ?_, ⟨0, by omega⟩, ?_, ?_⟩
  · simp
  · rw [List.getElem?_eq_getElem (by simp; omega)]
    simp
  · rw [List.getElem?_eq_getElem (by simp; omega)]
    simp

/-- Every word in `mvsLang n` has exact length `2 * n`. -/
theorem mvsLang_length {n : ℕ} {w : List Bool} (hw : w ∈ mvsLang n) : w.length = 2 * n :=
  hw.1

/-- The language generated by an `EarleyCFG G`. -/
def earleyLang {N T : Type} (G : EarleyCFG N T) : Language T :=
  { w : List T | G.Derives [Earley70ChartItemsCore.Symbol.nt G.start] (w.map Earley70ChartItemsCore.Symbol.term) }

/-- Membership in `earleyLang G` in terms of valid parse trees. -/
theorem mem_earleyLang_iff {N T : Type} {G : EarleyCFG N T} {w : List T} :
    w ∈ earleyLang G ↔ ∃ t : ParseTree N T, ValidTree G t (.nt G.start) ∧ t.yield = w :=
  derives_single_iff_validTree

/-- MVS25 Definition 2 grammar size: sum of right-hand side lengths over all rules of `G`. -/
def mvsGrammarSize {N T : Type} (G : EarleyCFG N T) : ℕ :=
  (G.rules.map fun r => r.rhs.length).sum

/-- `mvsGrammarSize G` is at most `templateCount G`. -/
theorem mvsGrammarSize_le_templateCount {N T : Type} (G : EarleyCFG N T) :
    mvsGrammarSize G ≤ templateCount G := by
  rw [mvsGrammarSize, templateCount_eq_sum]
  induction G.rules with
  | nil => simp
  | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Chomsky Normal Form (CNF): every production is either `A -> a` or `A -> B C`. -/
def IsCNF {N T : Type} (G : EarleyCFG N T) : Prop :=
  ∀ r ∈ G.rules, (∃ a : T, r.rhs = [.term a]) ∨ (∃ B C : N, r.rhs = [.nt B, .nt C])

/-- In a CNF grammar, every rule has RHS length `1` or `2`. -/
theorem IsCNF.rhs_length_bounds {N T : Type} {G : EarleyCFG N T} (hcnf : IsCNF G)
    {r : ProdRule N T} (hr : r ∈ G.rules) :
    1 ≤ r.rhs.length ∧ r.rhs.length ≤ 2 := by
  rcases hcnf r hr with ⟨a, h⟩ | ⟨B, C, h⟩ <;> simp [h]

/-- In a CNF grammar, the number of rules is at most `mvsGrammarSize G`. -/
theorem IsCNF.rules_length_le_size {N T : Type} {G : EarleyCFG N T} (hcnf : IsCNF G) :
    G.rules.length ≤ mvsGrammarSize G := by
  unfold mvsGrammarSize
  have haux : ∀ rs : List (ProdRule N T), (∀ r ∈ rs, 1 ≤ r.rhs.length) →
      rs.length ≤ (rs.map fun r => r.rhs.length).sum := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons r tl ih =>
        simp only [List.length_cons, List.map_cons, List.sum_cons]
        have h1 := hrs r (List.mem_cons_self ..)
        have h2 := ih (fun x hx => hrs x (List.mem_cons_of_mem r hx))
        omega
  exact haux G.rules (fun r hr => (hcnf.rhs_length_bounds hr).1)

/-- Finite set of left-hand side nonterminals appearing in `G.rules`. -/
noncomputable def lhsFinset {N T : Type} (G : EarleyCFG N T) : Finset N :=
  (G.rules.map ProdRule.lhs).toFinset

/-- Cardinality of `lhsFinset G` is at most `G.rules.length`. -/
theorem lhsFinset_card_le_rules_length {N T : Type} (G : EarleyCFG N T) :
    (lhsFinset G).card ≤ G.rules.length := by
  calc (lhsFinset G).card
      ≤ (G.rules.map ProdRule.lhs).length := List.toFinset_card_le _
    _ = G.rules.length := List.length_map ..

/-- Inversion helper for a valid parse tree rooted at a nonterminal `.nt A`. -/
theorem validTree_nt_elim {N T : Type} {G : EarleyCFG N T} {t : ParseTree N T} {A : N}
    (ht : ValidTree G t (.nt A)) :
    ∃ r cs, t = .node r cs ∧ r ∈ G.rules ∧ r.lhs = A ∧ ValidForest G cs r.rhs := by
  generalize hsym : Earley70ChartItemsCore.Symbol.nt A = sym at ht
  cases ht with
  | leaf _ => cases hsym
  | @node r cs hr hcs =>
      exact ⟨r, cs, rfl, hr, Earley70ChartItemsCore.Symbol.nt.inj hsym.symm, hcs⟩

/-- Any valid parse tree rooted at a nonterminal uses a rule whose LHS is in `lhsFinset G`. -/
theorem lhs_mem_lhsFinset_of_validTree {N T : Type} {G : EarleyCFG N T}
    {t : ParseTree N T} {A : N} (ht : ValidTree G t (.nt A)) :
    A ∈ lhsFinset G := by
  cases ht with
  | @node r cs hr _ =>
      rw [lhsFinset, List.mem_toFinset, List.mem_map]
      exact ⟨r, hr, rfl⟩

/-- Any grammar accepting a word of positive length has `1 <= mvsGrammarSize G`. -/
theorem one_le_mvsGrammarSize_of_pos_word {N T : Type} {G : EarleyCFG N T}
    {w : List T} (hw : w ∈ earleyLang G) (hpos : 1 ≤ w.length) :
    1 ≤ mvsGrammarSize G := by
  obtain ⟨t, ht, hy⟩ := mem_earleyLang_iff.mp hw
  have haux : ∀ (u : ParseTree N T) (s : ESym N T),
      ValidTree G u s → 1 ≤ u.yield.length →
      (∃ a, s = .term a) ∨ ∃ r ∈ G.rules, 1 ≤ r.rhs.length := by
    intro u s hs hlen
    cases hs with
    | leaf a => exact Or.inl ⟨a, rfl⟩
    | @node r cs hr hcs =>
        cases hrhs : r.rhs with
        | nil =>
            rw [hrhs] at hcs
            cases hcs
            simp at hlen
        | cons _ _ => exact Or.inr ⟨r, hr, by simp [hrhs]⟩
  rcases haux t (.nt G.start) ht (hy ▸ hpos) with ⟨a, hc⟩ | ⟨r, hr, hlen⟩
  · cases hc
  · unfold mvsGrammarSize
    have hmem : r.rhs.length ∈ G.rules.map (fun r => r.rhs.length) :=
      List.mem_map.mpr ⟨r, hr, rfl⟩
    exact Nat.le_trans hlen (List.le_sum_of_mem hmem)

/-! ## Section 2: Active Restriction, Reduction, and Observation 9 -/

mutual
/-- `TreeUsesRule t r` holds when production rule `r` occurs at some internal node of `t`. -/
def TreeUsesRule {N T : Type} : ParseTree N T → ProdRule N T → Prop
  | .leaf _, _ => False
  | .node r' cs, r => r' = r ∨ ForestUsesRule cs r

/-- `ForestUsesRule cs r` holds when rule `r` occurs in some tree of the forest `cs`. -/
def ForestUsesRule {N T : Type} : List (ParseTree N T) → ProdRule N T → Prop
  | [], _ => False
  | c :: cs, r => TreeUsesRule c r ∨ ForestUsesRule cs r
end

mutual
/-- `TreeHasNT t A` holds when some internal node of `t` has LHS nonterminal `A`. -/
def TreeHasNT {N T : Type} : ParseTree N T → N → Prop
  | .leaf _, _ => False
  | .node r cs, A => r.lhs = A ∨ ForestHasNT cs A

/-- `ForestHasNT cs A` holds when some tree in `cs` contains an internal node with LHS `A`. -/
def ForestHasNT {N T : Type} : List (ParseTree N T) → N → Prop
  | [], _ => False
  | c :: cs, A => TreeHasNT c A ∨ ForestHasNT cs A
end

/-- `ForestUsesRule` membership characterization. -/
theorem forestUsesRule_iff {N T : Type} {cs : List (ParseTree N T)} {r : ProdRule N T} :
    ForestUsesRule cs r ↔ ∃ c ∈ cs, TreeUsesRule c r := by
  induction cs with
  | nil => simp [ForestUsesRule]
  | cons c cs ih => simp [ForestUsesRule, ih]

/-- `ForestHasNT` membership characterization. -/
theorem forestHasNT_iff {N T : Type} {cs : List (ParseTree N T)} {A : N} :
    ForestHasNT cs A ↔ ∃ c ∈ cs, TreeHasNT c A := by
  induction cs with
  | nil => simp [ForestHasNT]
  | cons c cs ih => simp [ForestHasNT, ih]

/-- Helper extracting a matching right element from `List.Forall2`. -/
private theorem forall₂_exists_of_mem_left {α β : Type} {R : α → β → Prop}
    {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction h with
  | nil => cases hx
  | cons hxy _ ih =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨_, List.mem_cons_self .., hxy⟩
      · obtain ⟨y, hy, hR⟩ := ih hx'
        exact ⟨y, List.mem_cons_of_mem _ hy, hR⟩

/-- Every rule used in a valid tree of `G` belongs to `G.rules`. -/
theorem validTree_uses_mem {N T : Type} {G : EarleyCFG N T} :
    ∀ {t : ParseTree N T} {sym : ESym N T},
      ValidTree G t sym → ∀ r, TreeUsesRule t r → r ∈ G.rules
  | .leaf _, _, .leaf _, _, h => False.elim h
  | .node r' cs, _, .node hr hcs, r, h => by
      rcases h with rfl | hf
      · exact hr
      · rw [forestUsesRule_iff] at hf
        obtain ⟨c, hc, hcr⟩ := hf
        obtain ⟨s, _, hvc⟩ := forall₂_exists_of_mem_left hcs hc
        exact validTree_uses_mem hvc r hcr

/-- Transferring `ValidTree` along a rule-set inclusion (only for rules actually used in `t`). -/
theorem validTree_of_uses_subset {N T : Type} {G₁ G₂ : EarleyCFG N T} :
    ∀ {t : ParseTree N T} {sym : ESym N T},
      ValidTree G₁ t sym → (∀ r, TreeUsesRule t r → r ∈ G₂.rules) → ValidTree G₂ t sym
  | .leaf a, _, .leaf _, _ => .leaf a
  | .node r cs, _, .node _ hcs, hsub => by
      refine .node (hsub r (Or.inl rfl)) ?_
      have hfor : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
          List.Forall₂ (ValidTree G₁) xs syms →
          (∀ x ∈ xs, ∀ s, ValidTree G₁ x s →
            (∀ r', TreeUsesRule x r' → r' ∈ G₂.rules) → ValidTree G₂ x s) →
          (∀ r', ForestUsesRule xs r' → r' ∈ G₂.rules) →
          List.Forall₂ (ValidTree G₂) xs syms := by
        intro xs syms hfl ih hf
        induction hfl with
        | nil => exact .nil
        | cons hx _ ih' =>
            exact .cons
              (ih _ (List.mem_cons_self ..) _ hx (fun r' hr' => hf r' (Or.inl hr')))
              (ih' (fun y hy => ih y (List.mem_cons_of_mem _ hy))
                (fun r' hr' => hf r' (Or.inr hr')))
      exact hfor hcs (fun x _ s hx hxs => validTree_of_uses_subset hx hxs)
        (fun r' hr' => hsub r' (Or.inr hr'))

/-- Monotonicity of `ValidTree` under `G1.rules <= G2.rules`. -/
theorem validTree_mono {N T : Type} {G₁ G₂ : EarleyCFG N T}
    (hsub : ∀ r ∈ G₁.rules, r ∈ G₂.rules) {t : ParseTree N T} {sym : ESym N T}
    (ht : ValidTree G₁ t sym) : ValidTree G₂ t sym :=
  validTree_of_uses_subset ht (fun r hr => hsub r (validTree_uses_mem ht r hr))

/-- A rule `r` is active in `G` if it occurs in at least one valid parse tree rooted at `G.start`. -/
def RuleActive {N T : Type} (G : EarleyCFG N T) (r : ProdRule N T) : Prop :=
  ∃ t : ParseTree N T, ValidTree G t (.nt G.start) ∧ TreeUsesRule t r

/-- The active deduplicated subgrammar of `G`, keeping only rules occurring in valid parse trees. -/
noncomputable def activeSubgrammar {N T : Type} (G : EarleyCFG N T) : EarleyCFG N T where
  start := G.start
  rules := G.rules.dedup.filter fun r => decide (RuleActive G r)

/-- Membership characterization for `(activeSubgrammar G).rules`. -/
theorem mem_activeSubgrammar_rules {N T : Type} {G : EarleyCFG N T} {r : ProdRule N T} :
    r ∈ (activeSubgrammar G).rules ↔ r ∈ G.rules ∧ RuleActive G r := by
  simp [activeSubgrammar, List.mem_filter, List.mem_dedup]

/-- `(activeSubgrammar G).rules` has no duplicate productions. -/
theorem activeSubgrammar_nodup {N T : Type} (G : EarleyCFG N T) :
    (activeSubgrammar G).rules.Nodup :=
  List.Nodup.filter _ (List.nodup_dedup G.rules)

/-- `activeSubgrammar G` preserves `IsCNF`. -/
theorem activeSubgrammar_isCNF {N T : Type} {G : EarleyCFG N T} (hcnf : IsCNF G) :
    IsCNF (activeSubgrammar G) :=
  fun r hr => hcnf r (mem_activeSubgrammar_rules.mp hr).1

/-- `activeSubgrammar G` has the exact same valid parse trees rooted at `G.start` as `G`. -/
theorem validTree_activeSubgrammar_start_iff {N T : Type} {G : EarleyCFG N T}
    {t : ParseTree N T} :
    ValidTree (activeSubgrammar G) t (.nt G.start) ↔ ValidTree G t (.nt G.start) := by
  constructor
  · intro ht
    exact validTree_mono (fun r hr => (mem_activeSubgrammar_rules.mp hr).1) ht
  · intro ht
    exact validTree_of_uses_subset ht fun r hr =>
      mem_activeSubgrammar_rules.mpr ⟨validTree_uses_mem ht r hr, ⟨t, ht, hr⟩⟩

/-- `activeSubgrammar G` recognizes the exact same language as `G`. -/
theorem earleyLang_activeSubgrammar {N T : Type} (G : EarleyCFG N T) :
    earleyLang (activeSubgrammar G) = earleyLang G := by
  ext w
  rw [mem_earleyLang_iff, mem_earleyLang_iff]
  change (∃ t, ValidTree (activeSubgrammar G) t (.nt G.start) ∧ t.yield = w) ↔ _
  simp only [validTree_activeSubgrammar_start_iff]

/-- `activeSubgrammar G` preserves `SentenceUnambiguous`. -/
theorem sentenceUnambiguous_activeSubgrammar {N T : Type} {G : EarleyCFG N T}
    (hu : SentenceUnambiguous G) : SentenceUnambiguous (activeSubgrammar G) := by
  intro u t₁ t₂ h₁ h₂ hy₁ hy₂
  exact hu u t₁ t₂
    (validTree_activeSubgrammar_start_iff.mp h₁)
    (validTree_activeSubgrammar_start_iff.mp h₂) hy₁ hy₂

/-- Sum of a nonnegative weight over a sublist of a deduplicated list is bounded by the original. -/
private theorem sum_map_filter_dedup_le {α : Type} [DecidableEq α] (f : α → ℕ) (p : α → Bool)
    (l : List α) :
    ((l.dedup.filter p).map f).sum ≤ (l.map f).sum := by
  have h1 : ∀ xs : List α, ((xs.filter p).map f).sum ≤ (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x tl ih =>
        by_cases hx : p x = true
        · simp only [List.filter_cons_of_pos hx, List.map_cons, List.sum_cons]; omega
        · simp only [List.filter_cons_of_neg hx, List.map_cons, List.sum_cons]; omega
  have h2 : ∀ xs : List α, (xs.dedup.map f).sum ≤ (xs.map f).sum := by
    intro xs
    induction xs with
    | nil => simp
    | cons x tl ih =>
        by_cases hx : x ∈ tl
        · rw [List.dedup_cons_of_mem hx, List.map_cons, List.sum_cons]
          omega
        · rw [List.dedup_cons_of_notMem hx, List.map_cons, List.sum_cons,
            List.map_cons, List.sum_cons]
          omega
  exact Nat.le_trans (h1 l.dedup) (h2 l)

/-- `mvsGrammarSize (activeSubgrammar G) <= mvsGrammarSize G`. -/
theorem mvsGrammarSize_activeSubgrammar_le {N T : Type} (G : EarleyCFG N T) :
    mvsGrammarSize (activeSubgrammar G) ≤ mvsGrammarSize G := by
  change ((G.rules.dedup.filter fun r => decide (RuleActive G r)).map fun r => r.rhs.length).sum ≤
    (G.rules.map fun r => r.rhs.length).sum
  exact sum_map_filter_dedup_le (fun r => r.rhs.length) _ G.rules

/-- `lhsFinset (activeSubgrammar G)` is a subset of `lhsFinset G`. -/
theorem lhsFinset_activeSubgrammar_subset {N T : Type} (G : EarleyCFG N T) :
    lhsFinset (activeSubgrammar G) ⊆ lhsFinset G := by
  intro A hA
  rw [lhsFinset, List.mem_toFinset, List.mem_map] at hA ⊢
  obtain ⟨r, hr, rfl⟩ := hA
  exact ⟨r, (mem_activeSubgrammar_rules.mp hr).1, rfl⟩

/-- Extracting a top-down derivation to the LHS of any rule used in a valid parse tree. -/
private theorem derives_to_used_rule_lhs {N T : Type} {G : EarleyCFG N T} :
    ∀ {t : ParseTree N T} {sym : ESym N T} {r : ProdRule N T},
      ValidTree G t sym → TreeUsesRule t r →
      ∃ p q : List (ESym N T), G.Derives [sym] (p ++ [.nt r.lhs] ++ q)
  | .leaf _, _, _, .leaf _, h => False.elim h
  | .node r' cs, _, r, .node hr' hcs, huse => by
      rcases huse with rfl | hf
      · exact ⟨[], [], by simpa using EarleyCFG.Derives.refl G [.nt r'.lhs]⟩
      · have hfor : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
            List.Forall₂ (ValidTree G) xs syms →
            (∀ x ∈ xs, ∀ s, ValidTree G x s → TreeUsesRule x r →
              ∃ p q, G.Derives [s] (p ++ [.nt r.lhs] ++ q)) →
            ForestUsesRule xs r →
            ∃ p q, G.Derives syms (p ++ [.nt r.lhs] ++ q) := by
          intro xs syms hfl ih hf'
          induction hfl with
          | nil => cases hf'
          | @cons x s xs' syms' hx _ ih' =>
              rcases hf' with hxuse | htluse
              · obtain ⟨p, q, hder⟩ := ih x (List.mem_cons_self ..) s hx hxuse
                refine ⟨p, q ++ syms', ?_⟩
                simpa [List.append_assoc] using hder.append_right syms'
              · obtain ⟨p, q, hder⟩ := ih' (fun y hy => ih y (List.mem_cons_of_mem x hy)) htluse
                refine ⟨s :: p, q, ?_⟩
                simpa [List.append_assoc] using hder.append_left [s]
        obtain ⟨p, q, hder⟩ := hfor hcs
          (fun x _ s hx hu => derives_to_used_rule_lhs hx hu) hf
        exact ⟨p, q, (EarleyCFG.Derives.of_rule hr').trans hder⟩

/-- Extracting a valid subtree for any symbol in the RHS of a rule used in a valid parse tree. -/
private theorem validTree_of_used_rule_rhs {N T : Type} {G : EarleyCFG N T} :
    ∀ {t : ParseTree N T} {sym : ESym N T} {r : ProdRule N T},
      ValidTree G t sym → TreeUsesRule t r →
      ∀ s ∈ r.rhs, ∃ u : ParseTree N T, ValidTree G u s
  | .leaf _, _, _, .leaf _, h, _, _ => False.elim h
  | .node r' cs, _, r, .node _ hcs, huse, s, hs => by
      rcases huse with rfl | hf
      · have haux : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
            List.Forall₂ (ValidTree G) xs syms → s ∈ syms → ∃ u, ValidTree G u s := by
          intro xs syms hfl hsm
          induction hfl with
          | nil => cases hsm
          | cons hx _ ih =>
              rcases List.mem_cons.mp hsm with rfl | hsm'
              · exact ⟨_, hx⟩
              · exact ih hsm'
        exact haux hcs hs
      · have hfor : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
            List.Forall₂ (ValidTree G) xs syms →
            (∀ x ∈ xs, ∀ sym', ValidTree G x sym' → TreeUsesRule x r →
              ∃ u, ValidTree G u s) →
            ForestUsesRule xs r → ∃ u, ValidTree G u s := by
          intro xs syms hfl ih hf'
          induction hfl with
          | nil => cases hf'
          | cons hx _ ih' =>
              rcases hf' with h1 | h2
              · exact ih _ (List.mem_cons_self ..) _ hx h1
              · exact ih' (fun y hy => ih y (List.mem_cons_of_mem _ hy)) h2
        exact hfor hcs (fun x _ sym' hx hu => validTree_of_used_rule_rhs hx hu s hs) hf

/-- Whenever `earleyLang G` is nonempty, `activeSubgrammar G` is reduced (`IsReduced`). -/
theorem isReduced_activeSubgrammar {N T : Type} {G : EarleyCFG N T}
    (hne : (earleyLang G).Nonempty) : IsReduced (activeSubgrammar G) := by
  constructor
  · intro r hr
    obtain ⟨_, t, ht, huse⟩ := mem_activeSubgrammar_rules.mp hr
    have ht' : ValidTree (activeSubgrammar G) t (.nt G.start) :=
      validTree_activeSubgrammar_start_iff.mpr ht
    exact derives_to_used_rule_lhs ht' huse
  · intro sym hsym
    rcases hsym with rfl | ⟨r, hr, hsr⟩
    · obtain ⟨w, hw⟩ := hne
      rw [← earleyLang_activeSubgrammar] at hw
      exact ⟨w, hw⟩
    · obtain ⟨_, t, ht, huse⟩ := mem_activeSubgrammar_rules.mp hr
      have ht' : ValidTree (activeSubgrammar G) t (.nt G.start) :=
        validTree_activeSubgrammar_start_iff.mpr ht
      obtain ⟨u, hu⟩ := validTree_of_used_rule_rhs ht' huse sym hsr
      exact ⟨u.yield, validTree_derives hu⟩

/-- Every `SentenceUnambiguous` grammar with nonempty language has an `AllNTUnambiguous`
active subgrammar (directly applying `Earley70.reduced_sentenceUnambiguous_implies_allNT`). -/
theorem allNTUnambiguous_activeSubgrammar {N T : Type} {G : EarleyCFG N T}
    (hne : (earleyLang G).Nonempty) (hu : SentenceUnambiguous G) :
    AllNTUnambiguous (activeSubgrammar G) :=
  reduced_sentenceUnambiguous_implies_allNT
    (isReduced_activeSubgrammar hne)
    (sentenceUnambiguous_activeSubgrammar hu)

/-- Tree-level context plugging: if `t` is valid for `sym` and contains nonterminal `A`, then
there exist fixed prefix and suffix terminal strings `(p, q)` such that any valid tree `t'` for
`A` can be plugged into `t` to obtain a valid tree for `sym` yielding `p ++ t'.yield ++ q`. -/
theorem tree_context_plug {N T : Type} {G : EarleyCFG N T} :
    ∀ {t : ParseTree N T} {sym : ESym N T} {A : N},
      ValidTree G t sym → TreeHasNT t A →
      ∃ p q : List T, ∀ t' : ParseTree N T, ValidTree G t' (.nt A) →
        ∃ t_out : ParseTree N T, ValidTree G t_out sym ∧ t_out.yield = p ++ t'.yield ++ q
  | .leaf _, _, _, .leaf _, h => False.elim h
  | .node r cs, _, A, .node hr hcs, hhas => by
      rcases hhas with rfl | hf
      · exact ⟨[], [], fun t' ht' => ⟨t', ht', by simp⟩⟩
      · have hfor : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
            List.Forall₂ (ValidTree G) xs syms →
            (∀ x ∈ xs, ∀ s, ValidTree G x s → TreeHasNT x A →
              ∃ p q : List T, ∀ t', ValidTree G t' (.nt A) →
                ∃ x_out, ValidTree G x_out s ∧ x_out.yield = p ++ t'.yield ++ q) →
            ForestHasNT xs A →
            ∃ p q : List T, ∀ t', ValidTree G t' (.nt A) →
              ∃ xs_out, ValidForest G xs_out syms ∧ forestYield xs_out = p ++ t'.yield ++ q := by
          intro xs syms hfl ih hf'
          induction hfl with
          | nil => cases hf'
          | @cons x s xs' syms' hx htl ih' =>
              rcases hf' with h1 | h2
              · obtain ⟨p, q, hplug⟩ := ih x (List.mem_cons_self ..) s hx h1
                refine ⟨p, q ++ forestYield xs', fun t' ht' => ?_⟩
                obtain ⟨x_out, hx_out, hy⟩ := hplug t' ht'
                exact ⟨x_out :: xs', .cons hx_out htl, by simp [hy, List.append_assoc]⟩
              · obtain ⟨p, q, hplug⟩ := ih' (fun y hy => ih y (List.mem_cons_of_mem x hy)) h2
                refine ⟨x.yield ++ p, q, fun t' ht' => ?_⟩
                obtain ⟨xs_out, hxs_out, hy⟩ := hplug t' ht'
                exact ⟨x :: xs_out, .cons hx hxs_out, by simp [hy, List.append_assoc]⟩
        obtain ⟨p, q, hplug⟩ := hfor hcs (fun x _ s hx hh => tree_context_plug hx hh) hf
        refine ⟨p, q, fun t' ht' => ?_⟩
        obtain ⟨cs_out, hcs_out, hy⟩ := hplug t' ht'
        exact ⟨.node r cs_out, .node hr hcs_out, by simpa using hy⟩

/-- If rule `r` is used in `t`, then `t` contains nonterminal `r.lhs`. -/
theorem treeHasNT_of_treeUsesRule {N T : Type} :
    ∀ {t : ParseTree N T} {r : ProdRule N T}, TreeUsesRule t r → TreeHasNT t r.lhs
  | .leaf _, _, h => False.elim h
  | .node r' cs, r, h => by
      rcases h with rfl | hf
      · exact Or.inl rfl
      · right
        rw [forestHasNT_iff]
        rw [forestUsesRule_iff] at hf
        obtain ⟨c, hc, hcr⟩ := hf
        exact ⟨c, hc, treeHasNT_of_treeUsesRule hcr⟩

/-- If a valid tree `t` uses a rule `r` whose RHS contains `.nt A`, then `TreeHasNT t A`. -/
theorem treeHasNT_of_used_rhs_nt {N T : Type} {G : EarleyCFG N T} :
    ∀ {t : ParseTree N T} {sym : ESym N T} {r : ProdRule N T} {A : N},
      ValidTree G t sym → TreeUsesRule t r → Earley70ChartItemsCore.Symbol.nt A ∈ r.rhs → TreeHasNT t A
  | .leaf _, _, _, _, .leaf _, h, _ => False.elim h
  | .node r' cs, _, r, A, .node _ hcs, huse, hmem => by
      rcases huse with rfl | hf
      · right
        rw [forestHasNT_iff]
        have haux : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
            List.Forall₂ (ValidTree G) xs syms → Earley70ChartItemsCore.Symbol.nt A ∈ syms →
            ∃ c ∈ xs, TreeHasNT c A := by
          intro xs syms hfl hm
          induction hfl with
          | nil => cases hm
          | cons hx _ ih =>
              rcases List.mem_cons.mp hm with rfl | hm'
              · cases hx with
                | node _ _ => exact ⟨_, List.mem_cons_self .., Or.inl rfl⟩
              · obtain ⟨c, hc, hnt⟩ := ih hm'
                exact ⟨c, List.mem_cons_of_mem _ hc, hnt⟩
        exact haux hcs hmem
      · right
        rw [forestHasNT_iff]
        have hfor : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
            List.Forall₂ (ValidTree G) xs syms →
            (∀ x ∈ xs, ∀ s, ValidTree G x s → TreeUsesRule x r → TreeHasNT x A) →
            ForestUsesRule xs r → ∃ c ∈ xs, TreeHasNT c A := by
          intro xs syms hfl ih hf'
          induction hfl with
          | nil => cases hf'
          | cons hx _ ih' =>
              rcases hf' with h1 | h2
              · exact ⟨_, List.mem_cons_self .., ih _ (List.mem_cons_self ..) _ hx h1⟩
              · obtain ⟨c, hc, hnt⟩ := ih' (fun y hy => ih y (List.mem_cons_of_mem _ hy)) h2
                exact ⟨c, List.mem_cons_of_mem _ hc, hnt⟩
        exact hfor hcs (fun x _ s hx hu => treeHasNT_of_used_rhs_nt hx hu hmem) hf

/-- Canonical yield length of a nonterminal `A` in `G` (returning `0` if `A` has no valid tree). -/
noncomputable def ntLen {N T : Type} (G : EarleyCFG N T) (A : N) : ℕ :=
  if h : ∃ t : ParseTree N T, ValidTree G t (.nt A) then (Classical.choose h).yield.length else 0

/-- **Observation 9 (Fixed-Length Yield Invariance):** If every word in `earleyLang G` has length
`len` and nonterminal `A` appears in some valid parse tree of `G` rooted at `G.start`, then EVERY
valid parse tree rooted at `A` has yield length `ntLen G A`. -/
theorem obs9_fixed_length_nt {N T : Type} {G : EarleyCFG N T} {len : ℕ}
    (hlen : ∀ w ∈ earleyLang G, w.length = len)
    {A : N} (hocc : ∃ T0 : ParseTree N T, ValidTree G T0 (.nt G.start) ∧ TreeHasNT T0 A)
    {t : ParseTree N T} (ht : ValidTree G t (.nt A)) :
    t.yield.length = ntLen G A := by
  have hex : ∃ u : ParseTree N T, ValidTree G u (.nt A) := ⟨t, ht⟩
  unfold ntLen
  simp only [hex, ↓reduceDIte]
  obtain ⟨T0, hT0, hhas⟩ := hocc
  obtain ⟨p, q, hplug⟩ := tree_context_plug hT0 hhas
  obtain ⟨t1, ht1, hy1⟩ := hplug t ht
  obtain ⟨t2, ht2, hy2⟩ := hplug (Classical.choose hex) (Classical.choose_spec hex)
  have hl1 : t1.yield.length = len := hlen t1.yield (mem_earleyLang_iff.mpr ⟨t1, ht1, rfl⟩)
  have hl2 : t2.yield.length = len := hlen t2.yield (mem_earleyLang_iff.mpr ⟨t2, ht2, rfl⟩)
  rw [hy1, List.length_append, List.length_append] at hl1
  rw [hy2, List.length_append, List.length_append] at hl2
  omega

/-- Every LHS nonterminal of a rule in `activeSubgrammar G` occurs in some valid start tree. -/
theorem activeSubgrammar_lhs_occurs {N T : Type} {G : EarleyCFG N T}
    {r : ProdRule N T} (hr : r ∈ (activeSubgrammar G).rules) :
    ∃ T0 : ParseTree N T, ValidTree (activeSubgrammar G) T0 (.nt (activeSubgrammar G).start) ∧
      TreeHasNT T0 r.lhs := by
  obtain ⟨_, t, ht, huse⟩ := mem_activeSubgrammar_rules.mp hr
  exact ⟨t, validTree_activeSubgrammar_start_iff.mpr ht, treeHasNT_of_treeUsesRule huse⟩

/-- Every RHS nonterminal of a rule in `activeSubgrammar G` occurs in some valid start tree. -/
theorem activeSubgrammar_rhs_nt_occurs {N T : Type} {G : EarleyCFG N T}
    {r : ProdRule N T} (hr : r ∈ (activeSubgrammar G).rules) {A : N} (hA : Earley70ChartItemsCore.Symbol.nt A ∈ r.rhs) :
    ∃ T0 : ParseTree N T, ValidTree (activeSubgrammar G) T0 (.nt (activeSubgrammar G).start) ∧
      TreeHasNT T0 A := by
  obtain ⟨_, t, ht, huse⟩ := mem_activeSubgrammar_rules.mp hr
  have ht' : ValidTree (activeSubgrammar G) t (.nt G.start) :=
    validTree_activeSubgrammar_start_iff.mpr ht
  exact ⟨t, ht', treeHasNT_of_used_rhs_nt ht' huse hA⟩

/-- Yield length of a grammar symbol in `G` (`1` for terminals, `ntLen G A` for nonterminals). -/
noncomputable def symLen {N T : Type} (G : EarleyCFG N T) : ESym N T → ℕ
  | .term _ => 1
  | .nt A => ntLen G A

/-- On `activeSubgrammar G` of a fixed-length grammar, every valid tree for an active symbol has
yield length `symLen`. -/
theorem validTree_activeSubgrammar_yield_length {N T : Type} {G : EarleyCFG N T} {len : ℕ}
    (hlen : ∀ w ∈ earleyLang G, w.length = len)
    {t : ParseTree N T} {sym : ESym N T}
    (ht : ValidTree (activeSubgrammar G) t sym)
    (hocc : ∀ A, sym = .nt A →
      ∃ T0, ValidTree (activeSubgrammar G) T0 (.nt (activeSubgrammar G).start) ∧ TreeHasNT T0 A) :
    t.yield.length = symLen (activeSubgrammar G) sym := by
  cases sym with
  | term a =>
      cases ht
      rfl
  | nt A =>
      have hlen' : ∀ w ∈ earleyLang (activeSubgrammar G), w.length = len := by
        rw [earleyLang_activeSubgrammar]; exact hlen
      exact obs9_fixed_length_nt hlen' (hocc A rfl) ht

/-! ## Section 3: Unambiguous Fixed-Length `O(|G|^2)` CNF Normalization (`MVS25-E1`) -/

section FixedLengthCNF

variable {N T : Type}

/-- Predicate selecting symbols with positive yield length in `G`. -/
noncomputable def isPosSym (G : EarleyCFG N T) : ESym N T → Bool
  | .term _ => true
  | .nt A => decide (0 < ntLen G A)

/-- Strip zero-length nonterminals from the RHS of a production rule. -/
noncomputable def stripEpsRule (G : EarleyCFG N T) (r : ProdRule N T) : ProdRule N T :=
  ⟨r.lhs, r.rhs.filter (isPosSym G)⟩

/-- Step 1 of CNF conversion: eliminate zero-length nonterminals from a reduced fixed-length
grammar with zero rule blowup. -/
noncomputable def elimEpsCFG (G : EarleyCFG N T) : EarleyCFG N T where
  start := G.start
  rules := (G.rules.filter fun r => decide (0 < ntLen G r.lhs)).map (stripEpsRule G)

/-- Membership characterization for `(elimEpsCFG G).rules`. -/
theorem mem_elimEpsCFG_rules {G : EarleyCFG N T} {r' : ProdRule N T} :
    r' ∈ (elimEpsCFG G).rules ↔
      ∃ r ∈ G.rules, 0 < ntLen G r.lhs ∧ stripEpsRule G r = r' := by
  simp [elimEpsCFG, List.mem_map, List.mem_filter, and_assoc]

/-- `mvsGrammarSize (elimEpsCFG G) <= mvsGrammarSize G`. -/
theorem mvsGrammarSize_elimEpsCFG_le (G : EarleyCFG N T) :
    mvsGrammarSize (elimEpsCFG G) ≤ mvsGrammarSize G := by
  change (((G.rules.filter fun r => decide (0 < ntLen G r.lhs)).map (stripEpsRule G)).map
      fun r => r.rhs.length).sum ≤ (G.rules.map fun r => r.rhs.length).sum
  have haux : ∀ rs : List (ProdRule N T),
      (((rs.filter fun r => decide (0 < ntLen G r.lhs)).map (stripEpsRule G)).map
        fun r => r.rhs.length).sum ≤ (rs.map fun r => r.rhs.length).sum := by
    intro rs
    induction rs with
    | nil => simp
    | cons r tl ih =>
        simp only [List.filter_cons]
        split_ifs
        · simp only [List.map_cons, List.sum_cons, stripEpsRule]
          have hfl : (r.rhs.filter (isPosSym G)).length ≤ r.rhs.length := List.length_filter_le ..
          omega
        · simp only [List.map_cons, List.sum_cons]
          omega
  exact haux G.rules

/-- Every rule in `elimEpsCFG (activeSubgrammar G)` has nonempty RHS (`length >= 1`). -/
theorem elimEpsCFG_rhs_pos {G : EarleyCFG N T} {len : ℕ}
    (hlen : ∀ w ∈ earleyLang G, w.length = len)
    {r' : ProdRule N T} (hr' : r' ∈ (elimEpsCFG (activeSubgrammar G)).rules) :
    1 ≤ r'.rhs.length := by
  set Ga := activeSubgrammar G
  obtain ⟨r, hr, hpos, rfl⟩ := mem_elimEpsCFG_rules.mp hr'
  obtain ⟨_, T0, hT0, huse⟩ := mem_activeSubgrammar_rules.mp hr
  have hT0a : ValidTree Ga T0 (.nt Ga.start) := validTree_activeSubgrammar_start_iff.mpr hT0
  have hfor_ex : ∃ cs, ValidForest Ga cs r.rhs := by
    have haux : ∀ s ∈ r.rhs, ∃ u, ValidTree Ga u s :=
      fun s hs => validTree_of_used_rule_rhs hT0a huse s hs
    generalize r.rhs = syms at haux
    induction syms with
    | nil => exact ⟨[], .nil⟩
    | cons s ss ih =>
        obtain ⟨u, hu⟩ := haux s (List.mem_cons_self ..)
        obtain ⟨cs, hcs⟩ := ih (fun x hx => haux x (List.mem_cons_of_mem s hx))
        exact ⟨u :: cs, .cons hu hcs⟩
  obtain ⟨cs, hcs⟩ := hfor_ex
  have hy_len : (forestYield cs).length = ntLen Ga r.lhs := by
    have ht : ValidTree Ga (.node r cs) (.nt r.lhs) := .node hr hcs
    have hlen' : ∀ w ∈ earleyLang Ga, w.length = len := by
      rw [earleyLang_activeSubgrammar]; exact hlen
    exact obs9_fixed_length_nt hlen' (activeSubgrammar_lhs_occurs hr) ht
  have hex_pos : ∃ s ∈ r.rhs, isPosSym Ga s = true := by
    have haux : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
        ValidForest Ga xs syms →
        (∀ s ∈ syms, s ∈ r.rhs) →
        0 < (forestYield xs).length → ∃ s ∈ syms, isPosSym Ga s = true := by
      intro xs syms hfl hsub hyl
      induction hfl with
      | nil => simp at hyl
      | @cons x s xs' syms' hx _ ih =>
          rw [forestYield_cons, List.length_append] at hyl
          by_cases h1 : 0 < x.yield.length
          · refine ⟨s, List.mem_cons_self .., ?_⟩
            cases s with
            | term a => rfl
            | nt B =>
                have hocc := activeSubgrammar_rhs_nt_occurs hr
                  (hsub (.nt B) (List.mem_cons_self ..))
                have hlx : x.yield.length = ntLen Ga B :=
                  validTree_activeSubgrammar_yield_length hlen hx (fun A hA => by
                    cases hA; exact hocc)
                simp only [isPosSym, decide_eq_true_eq]
                omega
          · obtain ⟨s', hs', hp'⟩ := ih (fun y hy => hsub y (List.mem_cons_of_mem s hy)) (by omega)
            exact ⟨s', List.mem_cons_of_mem s hs', hp'⟩
    exact haux hcs (fun _ h => h) (by omega)
  obtain ⟨s, hs, hsp⟩ := hex_pos
  have hmem : s ∈ r.rhs.filter (isPosSym Ga) := List.mem_filter.mpr ⟨hs, hsp⟩
  exact List.length_pos_of_mem hmem

/-- Re-insert canonical zero-length trees for stripped symbols into a forest for `syms.filter p`. -/
private theorem reinsert_zero_forest {G : EarleyCFG N T} {len : ℕ}
    (hlen : ∀ w ∈ earleyLang G, w.length = len)
    {r : ProdRule N T} (hr : r ∈ (activeSubgrammar G).rules)
    {syms : List (ESym N T)} (hsub : ∀ s ∈ syms, s ∈ r.rhs)
    {cs' : List (ParseTree N T)}
    (hcs' : ValidForest (activeSubgrammar G) cs' (syms.filter (isPosSym (activeSubgrammar G)))) :
    ∃ cs : List (ParseTree N T),
      ValidForest (activeSubgrammar G) cs syms ∧ forestYield cs = forestYield cs' := by
  set Ga := activeSubgrammar G
  induction syms generalizing cs' with
  | nil =>
      cases hcs'
      exact ⟨[], .nil, rfl⟩
  | cons s ss ih =>
      simp only [List.filter_cons] at hcs'
      by_cases hp : isPosSym Ga s = true
      · simp only [hp, ↓reduceIte] at hcs'
        cases hcs' with
        | cons hc htl =>
            obtain ⟨cs, hcs, hy⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem s hx)) htl
            exact ⟨_ :: cs, .cons hc hcs, by simp [hy]⟩
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hcs'
        obtain ⟨cs, hcs, hy⟩ := ih (fun x hx => hsub x (List.mem_cons_of_mem s hx)) hcs'
        cases s with
        | term a => simp [isPosSym] at hp
        | nt B =>
            have hB_mem : Earley70ChartItemsCore.Symbol.nt B ∈ r.rhs := hsub (.nt B) (List.mem_cons_self ..)
            obtain ⟨_, T0, hT0, huse⟩ := mem_activeSubgrammar_rules.mp hr
            have hT0a : ValidTree Ga T0 (.nt Ga.start) :=
              validTree_activeSubgrammar_start_iff.mpr hT0
            obtain ⟨uB, huB⟩ := validTree_of_used_rule_rhs hT0a huse (.nt B) hB_mem
            have huB_len : uB.yield.length = ntLen Ga B :=
              validTree_activeSubgrammar_yield_length hlen huB (fun A hA => by
                cases hA; exact activeSubgrammar_rhs_nt_occurs hr hB_mem)
            have hzero : ntLen Ga B = 0 := by
              simp only [isPosSym, decide_eq_true_eq, not_lt, Nat.le_zero] at hp
              exact hp
            have huB_nil : uB.yield = [] := List.eq_nil_of_length_eq_zero (by omega)
            exact ⟨uB :: cs, .cons huB hcs, by simp [huB_nil, hy]⟩

/-- Forward translation from valid parse trees of `activeSubgrammar G` (with positive yield length)
to valid parse trees of `elimEpsCFG (activeSubgrammar G)`. -/
private theorem stripEps_tree_fwd {G : EarleyCFG N T} {len : ℕ}
    (hlen : ∀ w ∈ earleyLang G, w.length = len) :
    ∀ {t : ParseTree N T} {sym : ESym N T},
      ValidTree (activeSubgrammar G) t sym →
      isPosSym (activeSubgrammar G) sym = true →
      ∃ u : ParseTree N T, ValidTree (elimEpsCFG (activeSubgrammar G)) u sym ∧ u.yield = t.yield
  | .leaf a, _, .leaf _, _ => ⟨.leaf a, .leaf a, rfl⟩
  | .node r cs, _, .node hr hcs, hpos => by
      set Ga := activeSubgrammar G
      have hposA : 0 < ntLen Ga r.lhs := by
        simpa [isPosSym] using hpos
      have hfor : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
          ValidForest Ga xs syms →
          (∀ s ∈ syms, s ∈ r.rhs) →
          (∀ x ∈ xs, ∀ s, ValidTree Ga x s → isPosSym Ga s = true →
            ∃ u, ValidTree (elimEpsCFG Ga) u s ∧ u.yield = x.yield) →
          ∃ us, ValidForest (elimEpsCFG Ga) us (syms.filter (isPosSym Ga)) ∧
            forestYield us = forestYield xs := by
        intro xs syms hfl hsub ih
        induction hfl with
        | nil => exact ⟨[], .nil, rfl⟩
        | @cons x s xs' syms' hx _ ih' =>
            obtain ⟨us, hus, hy⟩ :=
              ih' (fun y hy => hsub y (List.mem_cons_of_mem s hy))
                (fun y hy => ih y (List.mem_cons_of_mem x hy))
            simp only [List.filter_cons]
            by_cases hp : isPosSym Ga s = true
            · simp only [hp, ↓reduceIte]
              obtain ⟨u, hu, huy⟩ := ih x (List.mem_cons_self ..) s hx hp
              exact ⟨u :: us, .cons hu hus, by simp [huy, hy]⟩
            · simp only [hp, Bool.false_eq_true, ↓reduceIte]
              cases s with
              | term a => simp [isPosSym] at hp
              | nt B =>
                  have hocc := activeSubgrammar_rhs_nt_occurs hr
                    (hsub (.nt B) (List.mem_cons_self ..))
                  have hxl : x.yield.length = ntLen Ga B :=
                    validTree_activeSubgrammar_yield_length hlen hx (fun A hA => by
                      cases hA; exact hocc)
                  have hzero : ntLen Ga B = 0 := by
                    simp only [isPosSym, decide_eq_true_eq, not_lt, Nat.le_zero] at hp
                    exact hp
                  have hxnil : x.yield = [] := List.eq_nil_of_length_eq_zero (by omega)
                  exact ⟨us, hus, by simp [hxnil, hy]⟩
      obtain ⟨us, hus, hy⟩ := hfor hcs (fun _ h => h)
        (fun x _ s hx hp => stripEps_tree_fwd hlen hx hp)
      have hrmem : stripEpsRule Ga r ∈ (elimEpsCFG Ga).rules :=
        mem_elimEpsCFG_rules.mpr ⟨r, hr, hposA, rfl⟩
      exact ⟨.node (stripEpsRule Ga r) us, .node hrmem hus, by simpa using hy⟩

/-- Backward translation from valid parse trees of `elimEpsCFG (activeSubgrammar G)` back to
`activeSubgrammar G`, together with `AllNTUnambiguous` when `G` is `SentenceUnambiguous`. -/
private theorem stripEps_tree_bwd_and_unamb {G : EarleyCFG N T} {len : ℕ}
    (hlen : ∀ w ∈ earleyLang G, w.length = len)
    (hne : (earleyLang G).Nonempty) (hu : SentenceUnambiguous G) :
    (∀ {u : ParseTree N T} {sym : ESym N T},
      ValidTree (elimEpsCFG (activeSubgrammar G)) u sym →
      ∃ t : ParseTree N T, ValidTree (activeSubgrammar G) t sym ∧ t.yield = u.yield) ∧
    AllNTUnambiguous (elimEpsCFG (activeSubgrammar G)) := by
  set Ga := activeSubgrammar G
  have hbwd : ∀ {u : ParseTree N T} {sym : ESym N T},
      ValidTree (elimEpsCFG Ga) u sym →
      ∃ t : ParseTree N T, ValidTree Ga t sym ∧ t.yield = u.yield := by
    have hsz : ∀ (sz : ℕ) (u : ParseTree N T) (sym : ESym N T), u.size ≤ sz →
        ValidTree (elimEpsCFG Ga) u sym →
        ∃ t : ParseTree N T, ValidTree Ga t sym ∧ t.yield = u.yield := by
      intro sz
      induction sz using Nat.strong_induction_on with
      | h sz ih =>
          intro u sym husz h
          cases h with
          | leaf a => exact ⟨.leaf a, .leaf a, rfl⟩
          | @node r' us hr' hus =>
              obtain ⟨r, hr, _, hreq⟩ := mem_elimEpsCFG_rules.mp hr'
              have hfor : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
                  ValidForest (elimEpsCFG Ga) xs syms →
                  forestSize xs < sz →
                  ∃ ts, ValidForest Ga ts syms ∧ forestYield ts = forestYield xs := by
                intro xs syms hfl hfsz
                induction hfl with
                | nil => exact ⟨[], .nil, rfl⟩
                | @cons x s xs' syms' hx _ ih'' =>
                    rw [forestSize_cons] at hfsz
                    obtain ⟨t, ht, hty⟩ := ih x.size (by omega) x s le_rfl hx
                    obtain ⟨ts, hts, htsy⟩ := ih'' (by omega)
                    exact ⟨t :: ts, .cons ht hts, by simp [hty, htsy]⟩
              have hfsz : forestSize us < sz := by simp only [ParseTree.size_node] at husz; omega
              obtain ⟨ts', hts', hty'⟩ := hfor hus hfsz
              have hts'' : ValidForest Ga ts' (r.rhs.filter (isPosSym Ga)) := by
                simpa [← hreq, stripEpsRule] using hts'
              obtain ⟨ts, hts, hty⟩ := reinsert_zero_forest hlen hr (fun _ h => h) hts''
              have hlhs : r.lhs = r'.lhs := by rw [← hreq]; rfl
              refine ⟨.node r ts, hlhs ▸ .node hr hts, ?_⟩
              simp [hty, hty']
    intro u sym h
    exact hsz u.size u sym le_rfl h
  refine ⟨hbwd, ?_⟩
  have hall : AllNTUnambiguous Ga := allNTUnambiguous_activeSubgrammar hne hu
  have hun : ∀ (sz : ℕ) (u₁ u₂ : ParseTree N T) (sym : ESym N T), u₁.size ≤ sz →
      ValidTree (elimEpsCFG Ga) u₁ sym → ValidTree (elimEpsCFG Ga) u₂ sym →
      u₁.yield = u₂.yield → u₁ = u₂ := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | h sz ih =>
        intro u₁ u₂ sym husz h₁ h₂ hy
        cases h₁ with
        | leaf a₁ =>
            cases h₂
            rfl
        | @node r₁ us₁ hr₁ hus₁ =>
            obtain ⟨r₂, us₂, rfl, hr₂, hl2eq, hus₂⟩ := validTree_nt_elim h₂
            obtain ⟨R₁, hR₁, _, hR₁_eq⟩ := mem_elimEpsCFG_rules.mp hr₁
            obtain ⟨R₂, hR₂, _, hR₂_eq⟩ := mem_elimEpsCFG_rules.mp hr₂
            have hfor_lift : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
                ValidForest (elimEpsCFG Ga) xs syms →
                ∃ ts, ValidForest Ga ts syms ∧ forestYield ts = forestYield xs := by
              intro xs syms hfl
              induction hfl with
              | nil => exact ⟨[], .nil, rfl⟩
              | cons hx _ ih' =>
                  obtain ⟨t, ht, hty⟩ := hbwd hx
                  obtain ⟨ts, hts, htsy⟩ := ih'
                  exact ⟨t :: ts, .cons ht hts, by simp [hty, htsy]⟩
            obtain ⟨ts₁', hts₁', hy₁'⟩ := hfor_lift hus₁
            obtain ⟨ts₂', hts₂', hy₂'⟩ := hfor_lift hus₂
            have hts₁'' : ValidForest Ga ts₁' (R₁.rhs.filter (isPosSym Ga)) := by
              simpa [← hR₁_eq, stripEpsRule] using hts₁'
            have hts₂'' : ValidForest Ga ts₂' (R₂.rhs.filter (isPosSym Ga)) := by
              simpa [← hR₂_eq, stripEpsRule] using hts₂'
            obtain ⟨ts₁, hts₁, hfy₁⟩ := reinsert_zero_forest hlen hR₁ (fun _ h => h) hts₁''
            obtain ⟨ts₂, hts₂, hfy₂⟩ := reinsert_zero_forest hlen hR₂ (fun _ h => h) hts₂''
            have hl₁ : R₁.lhs = r₁.lhs := by rw [← hR₁_eq]; rfl
            have hl₂ : R₂.lhs = r₁.lhs := by rw [← hl2eq, ← hR₂_eq]; rfl
            have ht1 : ValidTree Ga (.node R₁ ts₁) (.nt r₁.lhs) := hl₁ ▸ .node hR₁ hts₁
            have ht2 : ValidTree Ga (.node R₂ ts₂) (.nt r₁.lhs) := hl₂ ▸ .node hR₂ hts₂
            have hyeq : (ParseTree.node R₁ ts₁).yield = (ParseTree.node R₂ ts₂).yield := by
              simp only [ParseTree.yield_node, hfy₁, hfy₂, hy₁', hy₂']
              simpa using hy
            have hnode_eq : ParseTree.node R₁ ts₁ = ParseTree.node R₂ ts₂ :=
              hall r₁.lhs _ _ _ ht1 ht2 rfl hyeq.symm
            have hReq : R₁ = R₂ := (ParseTree.node.inj hnode_eq).1
            have hr_eq : r₁ = r₂ := by rw [← hR₁_eq, ← hR₂_eq, hReq]
            subst hr_eq
            congr 1
            have hlen_eq : ∀ {xs ys : List (ParseTree N T)} {syms : List (ESym N T)},
                ValidForest (elimEpsCFG Ga) xs syms →
                ValidForest (elimEpsCFG Ga) ys syms →
                (∀ s ∈ syms, s ∈ R₁.rhs) →
                forestSize xs < sz →
                forestYield xs = forestYield ys → xs = ys := by
              intro xs ys syms hfx hfy hsub hfsz hfy_eq
              induction hfx generalizing ys with
              | nil => cases hfy; rfl
              | @cons x s xs' syms' hx _ ihx =>
                  cases hfy with
                  | @cons y _ ys' _ hy htl' =>
                      rw [forestSize_cons] at hfsz
                      obtain ⟨tx, htx, htxy⟩ := hbwd hx
                      obtain ⟨ty, hty, htyy⟩ := hbwd hy
                      have hxy_len : x.yield.length = y.yield.length := by
                        have hs_mem : s ∈ R₁.rhs := hsub s (List.mem_cons_self ..)
                        have hocc : ∀ A, s = .nt A →
                            ∃ T0, ValidTree Ga T0 (.nt Ga.start) ∧ TreeHasNT T0 A := by
                          intro A hA; subst hA
                          exact activeSubgrammar_rhs_nt_occurs hR₁ hs_mem
                        rw [← htxy, ← htyy,
                          validTree_activeSubgrammar_yield_length hlen htx hocc,
                          validTree_activeSubgrammar_yield_length hlen hty hocc]
                      simp only [forestYield_cons] at hfy_eq
                      have hxy_eq : x.yield = y.yield := by
                        have := congrArg (List.take x.yield.length) hfy_eq
                        rw [List.take_left, List.take_left' hxy_len.symm] at this
                        exact this
                      have hrest_eq : forestYield xs' = forestYield ys' := by
                        rw [hxy_eq] at hfy_eq
                        exact List.append_cancel_left hfy_eq
                      have hx_eq_y : x = y := ih x.size (by omega) x y s le_rfl hx hy hxy_eq
                      have htl_eq := ihx htl' (fun z hz => hsub z (List.mem_cons_of_mem s hz))
                        (by omega) hrest_eq
                      rw [hx_eq_y, htl_eq]
            have hfsz : forestSize us₁ < sz := by simp only [ParseTree.size_node] at husz; omega
            have hus₂' : ValidForest (elimEpsCFG Ga) us₂ (R₁.rhs.filter (isPosSym Ga)) := by
              simpa [← hR₁_eq, stripEpsRule] using hus₂
            have hus₁' : ValidForest (elimEpsCFG Ga) us₁ (R₁.rhs.filter (isPosSym Ga)) := by
              simpa [← hR₁_eq, stripEpsRule] using hus₁
            exact hlen_eq hus₁' hus₂' (fun s hs => (List.mem_filter.mp hs).1)
              hfsz (by simpa using hy)
  intro A u t₁ t₂ h₁ h₂ hy₁ hy₂
  exact hun t₁.size t₁ t₂ (.nt A) le_rfl h₁ h₂ (hy₁.trans hy₂.symm)

/-- Nonterminal type for Step 2 (terminal isolation and right-comb binarization). -/
inductive BinNT (N T : Type) where
  | orig (A : N) : BinNT N T
  | termWrap (a : T) : BinNT N T
  | chain (r : ProdRule N T) (idx : ℕ) : BinNT N T
  deriving DecidableEq, Repr

/-- Map a symbol of `G` into a `BinNT` nonterminal (`orig` for NTs, `termWrap` for terminals). -/
def symToBinNT : ESym N T → BinNT N T
  | .nt A => .orig A
  | .term a => .termWrap a

/-- Inverse of `symToBinNT` on `orig` and `termWrap` (defaults to `orig` on `chain`). -/
def binNTToSym (fallback : N) : BinNT N T → ESym N T
  | .orig A => .nt A
  | .termWrap a => .term a
  | .chain _ _ => .nt fallback

/-- Left inverse property `binNTToSym fallback (symToBinNT s) = s`. -/
@[simp] theorem binNTToSym_symToBinNT (fallback : N) (s : ESym N T) :
    binNTToSym fallback (symToBinNT s) = s := by
  cases s <;> rfl

/-- Lift a symbol by wrapping nonterminals in `BinNT.orig` while leaving terminals untouched. -/
def liftOrigSym : ESym N T → ESym (BinNT N T) T
  | .nt A => .nt (.orig A)
  | .term a => .term a

/-- Right-comb binarization of a rule tail of length at least `2`. -/
def binarizeTail (lhs : BinNT N T) (r : ProdRule N T) (idx : ℕ) :
    List (ESym N T) → List (ProdRule (BinNT N T) T)
  | [] => []
  | [_] => []
  | [s₀, s₁] => [⟨lhs, [.nt (symToBinNT s₀), .nt (symToBinNT s₁)]⟩]
  | s₀ :: s₁ :: s₂ :: rest =>
      ⟨lhs, [.nt (symToBinNT s₀), .nt (.chain r (idx + 1))]⟩ ::
        binarizeTail (.chain r (idx + 1)) r (idx + 1) (s₁ :: s₂ :: rest)

/-- Binarized production rules generated for a single rule `r` (assuming `r.rhs.length >= 1`). -/
def binarizeRule (r : ProdRule N T) : List (ProdRule (BinNT N T) T) :=
  match r.rhs with
  | [] => []
  | [s] => [⟨.orig r.lhs, [liftOrigSym s]⟩]
  | s₀ :: s₁ :: rest => binarizeTail (.orig r.lhs) r 0 (s₀ :: s₁ :: rest)

/-- Collect all terminals occurring in a symbol list. -/
def symsTerms : List (ESym N T) → List T
  | [] => []
  | .term a :: rest => a :: symsTerms rest
  | .nt _ :: rest => symsTerms rest

/-- All distinct terminals occurring in rules of `G` with RHS length `>= 2`. -/
noncomputable def binTerms (G : EarleyCFG N T) : List T :=
  (G.rules.flatMap fun r => if 2 ≤ r.rhs.length then symsTerms r.rhs else []).dedup

/-- Step 2 of CNF conversion: isolate terminals and binarize all rules of length `>= 3`
(leaving only terminal rules `A -> a`, binary rules `A -> B C`, and unit rules `A -> B`). -/
noncomputable def binarizeCFG (G : EarleyCFG N T) : EarleyCFG (BinNT N T) T where
  start := .orig G.start
  rules :=
    (G.rules.flatMap binarizeRule) ++
      ((binTerms G).map fun a => ⟨.termWrap a, [.term a]⟩)

/-- Every rule produced by `binarizeTail` is binary (`[nt _, nt _]`) and has length bounded by
the tail length. -/
private theorem binarizeTail_props (lhs : BinNT N T) (r : ProdRule N T) (idx : ℕ)
    (ss : List (ESym N T)) :
    (binarizeTail lhs r idx ss).length ≤ ss.length ∧
    (∀ r' ∈ binarizeTail lhs r idx ss, ∃ B C, r'.rhs = [.nt B, .nt C]) := by
  induction ss generalizing lhs idx with
  | nil => simp [binarizeTail]
  | cons s₀ tl ih =>
      cases tl with
      | nil => simp [binarizeTail]
      | cons s₁ tl' =>
          cases tl' with
          | nil =>
              simp only [binarizeTail, List.length_cons, List.length_nil, List.mem_singleton]
              exact ⟨by omega, fun r' hr' => hr' ▸ ⟨_, _, rfl⟩⟩
          | cons s₂ rest =>
              have ⟨hlen, hbin⟩ := ih (.chain r (idx + 1)) (idx + 1)
              simp only [binarizeTail, List.length_cons, List.mem_cons] at hlen ⊢
              refine ⟨by omega, ?_⟩
              rintro r' (rfl | hmem)
              · exact ⟨_, _, rfl⟩
              · exact hbin r' hmem

/-- Every rule of `binarizeCFG G` is terminal (`A -> a`), binary (`A -> B C`), or unit (`A -> B`). -/
theorem binarizeCFG_rule_forms (G : EarleyCFG N T) {r : ProdRule (BinNT N T) T}
    (hr : r ∈ (binarizeCFG G).rules) :
    (∃ a, r.rhs = [.term a]) ∨ (∃ B C, r.rhs = [.nt B, .nt C]) ∨ (∃ B, r.rhs = [.nt B]) := by
  simp only [binarizeCFG, List.mem_append, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨r₀, _, hr₀⟩ | ⟨a, _, rfl⟩
  · unfold binarizeRule at hr₀
    cases h : r₀.rhs with
    | nil => rw [h] at hr₀; cases hr₀
    | cons s₀ tl =>
        cases tl with
        | nil =>
            rw [h] at hr₀
            simp only [List.mem_singleton] at hr₀
            subst hr₀
            cases s₀ with
            | term a => exact Or.inl ⟨a, rfl⟩
            | nt B => exact Or.inr (Or.inr ⟨.orig B, rfl⟩)
        | cons s₁ rest =>
            rw [h] at hr₀
            exact Or.inr (Or.inl ((binarizeTail_props _ _ _ _).2 r hr₀))
  · exact Or.inl ⟨a, rfl⟩

/-- `symsTerms ss` has length at most `ss.length`. -/
private theorem symsTerms_length_le (ss : List (ESym N T)) :
    (symsTerms ss).length ≤ ss.length := by
  induction ss with
  | nil => simp [symsTerms]
  | cons s tl ih =>
      cases s <;> simp only [symsTerms, List.length_cons] <;> omega

/-- Membership in `symsTerms`. -/
private theorem mem_symsTerms {a : T} {ss : List (ESym N T)} :
    a ∈ symsTerms ss ↔ Earley70ChartItemsCore.Symbol.term a ∈ ss := by
  induction ss with
  | nil => simp [symsTerms]
  | cons s tl ih =>
      cases s with
      | term b => simp [symsTerms, ih]
      | nt B => simp [symsTerms, ih]

/-- Rule count bound for `binarizeCFG G`: at most `2 * mvsGrammarSize G`. -/
theorem binarizeCFG_rules_length_le (G : EarleyCFG N T) :
    (binarizeCFG G).rules.length ≤ 2 * mvsGrammarSize G := by
  have h1 : (G.rules.flatMap binarizeRule).length ≤ mvsGrammarSize G := by
    unfold mvsGrammarSize
    induction G.rules with
    | nil => simp
    | cons r rs ih =>
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
        have hrlen : (binarizeRule r).length ≤ r.rhs.length := by
          unfold binarizeRule
          cases h : r.rhs with
          | nil => simp
          | cons s₀ tl =>
              cases tl with
              | nil => simp
              | cons s₁ rest => exact (binarizeTail_props _ _ _ _).1
        omega
  have h2 : (binTerms G).length ≤ mvsGrammarSize G := by
    unfold binTerms mvsGrammarSize
    have hded : ∀ xs : List T, xs.dedup.length ≤ xs.length :=
      fun xs => List.Sublist.length_le (List.dedup_sublist xs)
    refine Nat.le_trans (hded _) ?_
    induction G.rules with
    | nil => simp
    | cons r rs ih =>
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
        split_ifs
        · have := symsTerms_length_le r.rhs; omega
        · simp only [List.length_nil]; omega
  simp only [binarizeCFG, List.length_append, List.length_map]
  omega

/-- Helper showing `binarizeTail` never emits a `termWrap` LHS. -/
private theorem binarizeTail_lhs_ne_termWrap (lhs : BinNT N T) (r : ProdRule N T) (idx : ℕ)
    (ss : List (ESym N T)) (hneq : ∀ a, lhs ≠ .termWrap a) :
    ∀ r' ∈ binarizeTail lhs r idx ss, ∀ a, r'.lhs ≠ .termWrap a := by
  induction ss generalizing lhs idx with
  | nil => simp [binarizeTail]
  | cons s₀ tl ih =>
      cases tl with
      | nil => simp [binarizeTail]
      | cons s₁ tl' =>
          cases tl' with
          | nil =>
              simp only [binarizeTail, List.mem_singleton]
              rintro r' rfl a; exact hneq a
          | cons s₂ rest =>
              simp only [binarizeTail, List.mem_cons]
              rintro r' (rfl | hmem) a
              · exact hneq a
              · exact ih (.chain r (idx + 1)) (idx + 1) (fun _ h => by cases h) r' hmem a

/-- Any rule in `binarizeCFG G` with LHS `termWrap a` must be `{ lhs := .termWrap a, rhs := [.term a] }`. -/
private theorem binarizeCFG_termWrap_rule {G : EarleyCFG N T} {r : ProdRule (BinNT N T) T}
    (hr : r ∈ (binarizeCFG G).rules) {a : T} (hlhs : r.lhs = .termWrap a) :
    r = ⟨.termWrap a, [.term a]⟩ := by
  simp only [binarizeCFG, List.mem_append, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨r₀, _, hr₀⟩ | ⟨b, _, rfl⟩
  · exfalso
    unfold binarizeRule at hr₀
    cases h : r₀.rhs with
    | nil => rw [h] at hr₀; cases hr₀
    | cons s₀ tl =>
        cases tl with
        | nil =>
            rw [h] at hr₀; simp only [List.mem_singleton] at hr₀
            rw [hr₀] at hlhs; cases hlhs
        | cons s₁ rest =>
            rw [h] at hr₀
            exact binarizeTail_lhs_ne_termWrap (.orig r₀.lhs) r₀ 0 _ (fun _ hc => by cases hc)
              r hr₀ a hlhs
  · cases hlhs
    rfl

/-- Exact shape characterization of rules produced by `binarizeTail`. -/
private theorem binarizeTail_lhs_chain_spec (lhs : BinNT N T) (r : ProdRule N T) (idx : ℕ)
    (ss : List (ESym N T)) (hlhs : ∀ r₀ k, lhs = .chain r₀ k → r₀ = r ∧ k = idx) :
    ∀ r' ∈ binarizeTail lhs r idx ss,
      (∀ r₀ k, r'.lhs = .chain r₀ k →
        r₀ = r ∧ idx ≤ k ∧
        ∃ t₀ t₁ rest', ss.drop (k - idx) = t₀ :: t₁ :: rest' ∧
          ((rest' = [] ∧ r'.rhs = [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]) ∨
           (rest' ≠ [] ∧ r'.rhs = [.nt (symToBinNT t₀), .nt (.chain r (k + 1))]))) ∧
      (∀ A, r'.lhs = .orig A → lhs = .orig A ∧
        ∃ t₀ t₁ rest', ss = t₀ :: t₁ :: rest' ∧
          ((rest' = [] ∧ r'.rhs = [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]) ∨
           (rest' ≠ [] ∧ r'.rhs = [.nt (symToBinNT t₀), .nt (.chain r (idx + 1))]))) := by
  induction ss generalizing lhs idx with
  | nil => simp [binarizeTail]
  | cons s₀ tl ih =>
      cases tl with
      | nil => simp [binarizeTail]
      | cons s₁ tl' =>
          cases tl' with
          | nil =>
              simp only [binarizeTail, List.mem_singleton]
              rintro r' rfl
              constructor
              · intro r₀ k hk
                obtain ⟨rfl, rfl⟩ := hlhs r₀ k hk
                exact ⟨rfl, le_rfl, s₀, s₁, [], by simp, Or.inl ⟨rfl, rfl⟩⟩
              · intro A hA
                exact ⟨hA, s₀, s₁, [], rfl, Or.inl ⟨rfl, rfl⟩⟩
          | cons s₂ rest =>
              simp only [binarizeTail, List.mem_cons]
              rintro r' (rfl | hmem)
              · constructor
                · intro r₀ k hk
                  obtain ⟨rfl, rfl⟩ := hlhs r₀ k hk
                  exact ⟨rfl, le_rfl, s₀, s₁, s₂ :: rest, by simp, Or.inr ⟨by simp, rfl⟩⟩
                · intro A hA
                  exact ⟨hA, s₀, s₁, s₂ :: rest, rfl, Or.inr ⟨by simp, rfl⟩⟩
              · have hrec := ih (.chain r (idx + 1)) (idx + 1) (fun r₀ k hk => by
                  cases hk; exact ⟨rfl, rfl⟩) r' hmem
                constructor
                · intro r₀ k hk
                  obtain ⟨rfl, hle, t₀, t₁, rest', hdrop, hcases⟩ := hrec.1 r₀ k hk
                  have hsub : k - idx = (k - (idx + 1)) + 1 := by omega
                  refine ⟨rfl, by omega, t₀, t₁, rest', ?_, hcases⟩
                  rw [hsub, List.drop_succ_cons]
                  exact hdrop
                · intro A hA
                  obtain ⟨hc, _⟩ := hrec.2 A hA
                  cases hc

/-- Forward translation of a valid forest for a rule tail into a right-comb tree in `binarizeCFG`. -/
private theorem binarize_tail_fwd {G : EarleyCFG N T} {r : ProdRule N T} :
    ∀ (lhs : BinNT N T) (idx : ℕ) (ss : List (ESym N T)) (cs : List (ParseTree N T)),
      (∀ r' ∈ binarizeTail lhs r idx ss, r' ∈ (binarizeCFG G).rules) →
      (∀ s ∈ ss, s ∈ r.rhs) →
      2 ≤ ss.length →
      ValidForest G cs ss →
      (∀ c ∈ cs, ∀ s, ValidTree G c s →
        ∃ t', ValidTree (binarizeCFG G) t' (.nt (symToBinNT s)) ∧ t'.yield = c.yield) →
      ∃ t', ValidTree (binarizeCFG G) t' (.nt lhs) ∧ t'.yield = forestYield cs := by
  intro lhs idx ss
  induction ss generalizing lhs idx with
  | nil => intro _ _ _ h2; simp at h2
  | cons s₀ tl ih =>
      cases tl with
      | nil => intro _ _ _ h2; simp at h2
      | cons s₁ tl' =>
          cases tl' with
          | nil =>
              intro cs hrm _ _ hcs ihc
              cases hcs with
              | cons hc₀ hrest =>
                  cases hrest with
                  | cons hc₁ hnil =>
                      cases hnil
                      obtain ⟨t₀, ht₀, hy₀⟩ := ihc _ (List.mem_cons_self ..) _ hc₀
                      obtain ⟨t₁, ht₁, hy₁⟩ := ihc _ (by simp) _ hc₁
                      have hrule : ⟨lhs, [.nt (symToBinNT s₀), .nt (symToBinNT s₁)]⟩ ∈
                          (binarizeCFG G).rules := hrm _ (by simp [binarizeTail])
                      refine ⟨.node ⟨lhs, [.nt (symToBinNT s₀), .nt (symToBinNT s₁)]⟩ [t₀, t₁],
                        .node hrule (.cons ht₀ (.cons ht₁ .nil)), ?_⟩
                      simp [hy₀, hy₁]
          | cons s₂ rest =>
              intro cs hrm hsub _ hcs ihc
              cases hcs with
              | cons hc₀ hrest =>
                  obtain ⟨t₀, ht₀, hy₀⟩ := ihc _ (List.mem_cons_self ..) _ hc₀
                  obtain ⟨t_tail, ht_tail, hy_tail⟩ := ih (.chain r (idx + 1)) (idx + 1) _
                    (fun r' hr' => hrm r' (by simp [binarizeTail, hr']))
                    (fun s hs => hsub s (List.mem_cons_of_mem s₀ hs))
                    (by simp) hrest (fun c hc => ihc c (List.mem_cons_of_mem _ hc))
                  have hrule : ⟨lhs, [.nt (symToBinNT s₀), .nt (.chain r (idx + 1))]⟩ ∈
                      (binarizeCFG G).rules := hrm _ (by simp [binarizeTail])
                  refine ⟨.node ⟨lhs, [.nt (symToBinNT s₀), .nt (.chain r (idx + 1))]⟩ [t₀, t_tail],
                    .node hrule (.cons ht₀ (.cons ht_tail .nil)), ?_⟩
                  simp [hy₀, hy_tail]

/-- Forward parse-tree translation from `G` (with nonempty rule RHSs) to `binarizeCFG G`. -/
theorem binarizeCFG_tree_fwd {G : EarleyCFG N T} (hpos : ∀ r ∈ G.rules, 1 ≤ r.rhs.length) :
    ∀ {t : ParseTree N T} {A : N},
      ValidTree G t (.nt A) →
      ∃ t' : ParseTree (BinNT N T) T,
        ValidTree (binarizeCFG G) t' (.nt (.orig A)) ∧ t'.yield = t.yield := by
  have hmain : ∀ (sz : ℕ) (t : ParseTree N T) (A : N), t.size ≤ sz →
      ValidTree G t (.nt A) →
      ∃ t' : ParseTree (BinNT N T) T,
        ValidTree (binarizeCFG G) t' (.nt (.orig A)) ∧ t'.yield = t.yield := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | h sz ih =>
        intro t A hsz h
        obtain ⟨r, cs, rfl, hr, rfl, hcs⟩ := validTree_nt_elim h
        have h1 := hpos r hr
        cases hrhs : r.rhs with
        | nil => simp [hrhs] at h1
        | cons s₀ tl =>
            cases tl with
            | nil =>
                rw [hrhs] at hcs
                cases hcs with
                | @cons c₀ _ _ _ hc₀ hnil =>
                    cases hnil
                    have hrule : ⟨.orig r.lhs, [liftOrigSym s₀]⟩ ∈ (binarizeCFG G).rules := by
                      simp only [binarizeCFG, List.mem_append, List.mem_flatMap]
                      left
                      exact ⟨r, hr, by simp [binarizeRule, hrhs]⟩
                    cases s₀ with
                    | term a =>
                        cases hc₀
                        exact ⟨.node ⟨.orig r.lhs, [.term a]⟩ [.leaf a],
                          .node hrule (.cons (.leaf a) .nil), by simp⟩
                    | nt B =>
                        have hlt : c₀.size < sz := by
                          simp only [ParseTree.size_node, forestSize_cons,
                            forestSize_nil] at hsz; omega
                        obtain ⟨t₀, ht₀, hy₀⟩ := ih c₀.size hlt c₀ B le_rfl hc₀
                        exact ⟨.node ⟨.orig r.lhs, [.nt (.orig B)]⟩ [t₀],
                          .node hrule (.cons ht₀ .nil), by simp [hy₀]⟩
            | cons s₁ rest =>
                have hlen2 : 2 ≤ r.rhs.length := by simp [hrhs]
                have hrm : ∀ r' ∈ binarizeTail (.orig r.lhs) r 0 (s₀ :: s₁ :: rest),
                    r' ∈ (binarizeCFG G).rules := fun r' hr' => by
                  simp only [binarizeCFG, List.mem_append, List.mem_flatMap]
                  left
                  exact ⟨r, hr, by simp [binarizeRule, hrhs, hr']⟩
                have hcs' : ValidForest G cs (s₀ :: s₁ :: rest) := hrhs ▸ hcs
                have hcs_size_le : ∀ c ∈ cs, c.size < sz := by
                  have hfsz : forestSize cs < sz := by
                    simp only [ParseTree.size_node] at hsz; omega
                  have hmem_le : ∀ {xs : List (ParseTree N T)} {c : ParseTree N T},
                      c ∈ xs → c.size ≤ forestSize xs := by
                    intro xs c hc
                    induction xs with
                    | nil => cases hc
                    | cons x tl iht =>
                        simp only [forestSize_cons]
                        rcases List.mem_cons.mp hc with rfl | hc'
                        · omega
                        · have := iht hc'; omega
                  intro c hc
                  exact Nat.lt_of_le_of_lt (hmem_le hc) hfsz
                have ihc : ∀ c ∈ cs, ∀ s, ValidTree G c s →
                    ∃ t', ValidTree (binarizeCFG G) t' (.nt (symToBinNT s)) ∧
                      t'.yield = c.yield := by
                  intro c hc s hs
                  cases s with
                  | nt B => exact ih c.size (hcs_size_le c hc) c B le_rfl hs
                  | term a =>
                      cases hs
                      have hterm : a ∈ binTerms G := by
                        rw [binTerms, List.mem_dedup, List.mem_flatMap]
                        refine ⟨r, hr, ?_⟩
                        simp only [hlen2, ↓reduceIte, mem_symsTerms]
                        have hfor_mem : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)},
                            ValidForest G xs syms →
                            ParseTree.leaf a ∈ xs → Earley70ChartItemsCore.Symbol.term a ∈ syms := by
                          intro xs syms hfl hm
                          induction hfl with
                          | nil => cases hm
                          | cons hx _ ih' =>
                              rcases List.mem_cons.mp hm with rfl | hm'
                              · cases hx; exact List.mem_cons_self ..
                              · exact List.mem_cons_of_mem _ (ih' hm')
                        exact hfor_mem hcs hc
                      have htw : ⟨.termWrap a, [.term a]⟩ ∈ (binarizeCFG G).rules := by
                        simp only [binarizeCFG, List.mem_append, List.mem_map]
                        right; exact ⟨a, hterm, rfl⟩
                      exact ⟨.node ⟨.termWrap a, [.term a]⟩ [.leaf a],
                        .node htw (.cons (.leaf a) .nil), by simp⟩
                obtain ⟨t', ht', hy'⟩ := binarize_tail_fwd (.orig r.lhs) 0
                  (s₀ :: s₁ :: rest) cs hrm (fun s hs => by rw [hrhs]; exact hs)
                  (by simp) hcs' ihc
                exact ⟨t', ht', by simpa using hy'⟩
  intro t A ht
  exact hmain t.size t A le_rfl ht

/-- Concrete structural collapse of a `binarizeCFG` parse tree back into a `G` parse tree. -/
def collapseBinTree (fb : N) : ParseTree (BinNT N T) T → ParseTree N T
  | .leaf a => .leaf a
  | .node ⟨.termWrap a, [.term _]⟩ _ => .leaf a
  | .node ⟨.orig A, [.term a]⟩ _ => .node ⟨A, [.term a]⟩ [.leaf a]
  | .node ⟨.orig A, [.nt (.orig B)]⟩ [c₀] => .node ⟨A, [.nt B]⟩ [collapseBinTree fb c₀]
  | .node ⟨.orig _, [.nt _, .nt (.chain r _)]⟩ [c₀, c₁] =>
      .node r (collapseBinTree fb c₀ :: collapseBinChain fb c₁)
  | .node ⟨.orig A, [.nt s₀, .nt s₁]⟩ [c₀, c₁] =>
      .node ⟨A, [binNTToSym fb s₀, binNTToSym fb s₁]⟩
        [collapseBinTree fb c₀, collapseBinTree fb c₁]
  | .node _ _ => .node ⟨fb, []⟩ []
where
  -- Collapse a right-comb `chain` subtree back into the corresponding child forest in `G`.
  collapseBinChain (fb : N) : ParseTree (BinNT N T) T → List (ParseTree N T)
    | .node ⟨.chain _ _, [.nt _, .nt (.chain _ _)]⟩ [c₀, c₁] =>
        collapseBinTree fb c₀ :: collapseBinChain fb c₁
    | .node ⟨.chain _ _, [.nt _, .nt _]⟩ [c₀, c₁] =>
        [collapseBinTree fb c₀, collapseBinTree fb c₁]
    | _ => []

/-- Helper verifying that `collapseBinTree` / `collapseBinChain` is sound, yield-preserving, and
injective on valid `binarizeCFG G` trees. -/
theorem collapseBinTree_spec (G : EarleyCFG N T) :
    (∀ {t' : ParseTree (BinNT N T) T} {A : N},
      ValidTree (binarizeCFG G) t' (.nt (.orig A)) →
      ValidTree G (collapseBinTree G.start t') (.nt A) ∧
      (collapseBinTree G.start t').yield = t'.yield) ∧
    (∀ {t₁ t₂ : ParseTree (BinNT N T) T} {A : N},
      ValidTree (binarizeCFG G) t₁ (.nt (.orig A)) →
      ValidTree (binarizeCFG G) t₂ (.nt (.orig A)) →
      collapseBinTree G.start t₁ = collapseBinTree G.start t₂ → t₁ = t₂) := by
  let fb := G.start
  have hsound : ∀ (sz : ℕ),
      (∀ (t' : ParseTree (BinNT N T) T) (A : N), t'.size ≤ sz →
        ValidTree (binarizeCFG G) t' (.nt (.orig A)) →
        ValidTree G (collapseBinTree fb t') (.nt A) ∧
        (collapseBinTree fb t').yield = t'.yield) ∧
      (∀ (t' : ParseTree (BinNT N T) T) (r : ProdRule N T) (k : ℕ), t'.size ≤ sz →
        r ∈ G.rules → 1 ≤ k → k + 2 ≤ r.rhs.length →
        ValidTree (binarizeCFG G) t' (.nt (.chain r k)) →
        ValidForest G (collapseBinTree.collapseBinChain fb t') (r.rhs.drop k) ∧
        forestYield (collapseBinTree.collapseBinChain fb t') = t'.yield) := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | h sz ih =>
        have hsym : ∀ (t' : ParseTree (BinNT N T) T) (s : ESym N T), t'.size < sz →
            ValidTree (binarizeCFG G) t' (.nt (symToBinNT s)) →
            ValidTree G (collapseBinTree fb t') s ∧ (collapseBinTree fb t').yield = t'.yield := by
          intro t' s hlt ht'
          cases s with
          | nt B => exact (ih t'.size hlt).1 t' B le_rfl ht'
          | term a =>
              obtain ⟨r', cs', rfl, hr', hlhs', hcs'⟩ := validTree_nt_elim ht'
              have hreq := binarizeCFG_termWrap_rule hr' hlhs'
              rw [hreq] at hcs' ⊢
              cases hcs' with
              | cons hc hnil =>
                  cases hnil; cases hc
                  exact ⟨.leaf a, by simp [collapseBinTree]⟩
        constructor
        · intro t' A hsz ht'
          obtain ⟨r', cs', rfl, hr', hlhs', hcs'⟩ := validTree_nt_elim ht'
          have hr'_mem : r' ∈ G.rules.flatMap binarizeRule := by
            simp only [binarizeCFG, List.mem_append, List.mem_map] at hr'
            rcases hr' with h | ⟨b, _, heq⟩
            · exact h
            · rw [← heq] at hlhs'; cases hlhs'
          rw [List.mem_flatMap] at hr'_mem
          obtain ⟨r, hr, hr_bin⟩ := hr'_mem
          unfold binarizeRule at hr_bin
          cases hrhs : r.rhs with
          | nil => rw [hrhs] at hr_bin; cases hr_bin
          | cons s₀ tl =>
              cases tl with
              | nil =>
                  rw [hrhs] at hr_bin; simp only [List.mem_singleton] at hr_bin
                  rw [hr_bin] at hlhs'
                  have hlhs : r.lhs = A := by cases hlhs'; rfl
                  have hr_eq' : r' = ⟨.orig A, [liftOrigSym s₀]⟩ := by
                    rw [hr_bin, hlhs]
                  rw [hr_eq'] at hcs' ⊢
                  cases hcs' with
                  | @cons c₀ _ _ _ hc₀ hnil =>
                      cases hnil
                      cases s₀ with
                      | term a =>
                          cases hc₀
                          have hr_eq : ⟨A, [.term a]⟩ = r := by
                            cases r with | mk l rh =>
                            simp only [ProdRule.mk.injEq] at *; exact ⟨hlhs.symm, hrhs.symm⟩
                          simp only [liftOrigSym, collapseBinTree]
                          refine ⟨?_, by simp⟩
                          rw [hr_eq, ← hlhs]
                          exact .node hr (hrhs ▸ List.Forall₂.cons (.leaf a) .nil)
                      | nt B =>
                          have hlt : c₀.size < sz := by
                            simp only [ParseTree.size_node, forestSize_cons,
                              forestSize_nil] at hsz; omega
                          obtain ⟨hvb, hyb⟩ := (ih c₀.size hlt).1 c₀ B le_rfl hc₀
                          have hr_eq : ⟨A, [.nt B]⟩ = r := by
                            cases r with | mk l rh =>
                            simp only [ProdRule.mk.injEq] at *; exact ⟨hlhs.symm, hrhs.symm⟩
                          simp only [liftOrigSym, collapseBinTree]
                          refine ⟨?_, by simp [hyb]⟩
                          rw [hr_eq, ← hlhs]
                          exact .node hr (hrhs ▸ List.Forall₂.cons hvb .nil)
              | cons s₁ rest =>
                  rw [hrhs] at hr_bin
                  have hsp := (binarizeTail_lhs_chain_spec (.orig r.lhs) r 0 (s₀ :: s₁ :: rest)
                    (fun _ _ h => by cases h) r' hr_bin).2 A hlhs'
                  obtain ⟨horig, t₀, t₁, rest', hss, hcases⟩ := hsp
                  have hlhs : r.lhs = A := by cases horig; rfl
                  rcases hcases with ⟨rfl, hrhs'⟩ | ⟨hne, hrhs'⟩
                  · have hr_eq' : r' = ⟨.orig A, [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]⟩ := by
                      cases r'; simp only [ProdRule.mk.injEq] at *; exact ⟨hlhs', hrhs'⟩
                    rw [hr_eq'] at hcs' ⊢
                    cases hcs' with
                    | @cons c₀ _ _ _ hc₀ hrest =>
                        cases hrest with
                        | @cons c₁ _ _ _ hc₁ hnil =>
                            cases hnil
                            have hlt0 : c₀.size < sz := by
                              simp only [ParseTree.size_node, forestSize_cons,
                                forestSize_nil] at hsz; omega
                            have hlt1 : c₁.size < sz := by
                              simp only [ParseTree.size_node, forestSize_cons,
                                forestSize_nil] at hsz; omega
                            obtain ⟨hv₀, hy₀⟩ := hsym c₀ t₀ hlt0 hc₀
                            obtain ⟨hv₁, hy₁⟩ := hsym c₁ t₁ hlt1 hc₁
                            have hr_eq : ⟨A, [t₀, t₁]⟩ = r := by
                              cases r with | mk l rh =>
                              simp only [ProdRule.mk.injEq] at *
                              exact ⟨hlhs.symm, by rw [← hss, ← hrhs]⟩
                            have hcol : collapseBinTree fb
                                (.node ⟨.orig A, [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]⟩
                                  [c₀, c₁]) =
                                .node ⟨A, [t₀, t₁]⟩
                                  [collapseBinTree fb c₀, collapseBinTree fb c₁] := by
                              cases t₀ <;> cases t₁ <;> rfl
                            rw [hcol]
                            refine ⟨?_, by simp [hy₀, hy₁]⟩
                            rw [hr_eq, ← hlhs]
                            exact .node hr (by rw [hrhs, hss]; exact .cons hv₀ (.cons hv₁ .nil))
                  · have hr_eq' : r' = ⟨.orig A, [.nt (symToBinNT t₀), .nt (.chain r 1)]⟩ := by
                      cases r'; simp only [ProdRule.mk.injEq] at *; exact ⟨hlhs', hrhs'⟩
                    rw [hr_eq'] at hcs' ⊢
                    cases hcs' with
                    | @cons c₀ _ _ _ hc₀ hrest =>
                        cases hrest with
                        | @cons c₁ _ _ _ hc₁ hnil =>
                            cases hnil
                            have hlt0 : c₀.size < sz := by
                              simp only [ParseTree.size_node, forestSize_cons,
                                forestSize_nil] at hsz; omega
                            have hlt1 : c₁.size < sz := by
                              simp only [ParseTree.size_node, forestSize_cons,
                                forestSize_nil] at hsz; omega
                            obtain ⟨hv₀, hy₀⟩ := hsym c₀ t₀ hlt0 hc₀
                            have hlen3 : 1 + 2 ≤ r.rhs.length := by
                              rw [hrhs, hss]; cases rest' with
                              | nil => exact absurd rfl hne
                              | cons _ _ => simp
                            obtain ⟨hv₁, hy₁⟩ :=
                              (ih c₁.size hlt1).2 c₁ r 1 le_rfl hr le_rfl hlen3 hc₁
                            have hreq_rhs : r.rhs = t₀ :: r.rhs.drop 1 := by
                              rw [hrhs, hss]; simp
                            simp only [collapseBinTree]
                            exact ⟨hlhs ▸ .node hr (hreq_rhs ▸ .cons hv₀ hv₁),
                              by simp [hy₀, hy₁]⟩
        · intro t' r k hsz hr hk1 hklen ht'
          obtain ⟨r', cs', rfl, hr', hlhs', hcs'⟩ := validTree_nt_elim ht'
          have hr'_mem : r' ∈ G.rules.flatMap binarizeRule := by
            simp only [binarizeCFG, List.mem_append, List.mem_map] at hr'
            rcases hr' with h | ⟨b, _, heq⟩
            · exact h
            · rw [← heq] at hlhs'; cases hlhs'
          rw [List.mem_flatMap] at hr'_mem
          obtain ⟨r₀, _, hr₀_bin⟩ := hr'_mem
          unfold binarizeRule at hr₀_bin
          cases hrhs : r₀.rhs with
          | nil => rw [hrhs] at hr₀_bin; cases hr₀_bin
          | cons s₀ tl =>
              cases tl with
              | nil =>
                  rw [hrhs] at hr₀_bin; simp only [List.mem_singleton] at hr₀_bin
                  rw [hr₀_bin] at hlhs'; cases hlhs'
              | cons s₁ rest =>
                  rw [hrhs] at hr₀_bin
                  have hsp := (binarizeTail_lhs_chain_spec (.orig r₀.lhs) r₀ 0
                    (s₀ :: s₁ :: rest) (fun _ _ h => by cases h) r' hr₀_bin).1 r k hlhs'
                  obtain ⟨rfl, _, t₀, t₁, rest', hdrop, hcases⟩ := hsp
                  have hdrop' : r.rhs.drop k = t₀ :: t₁ :: rest' := by
                    simpa [hrhs] using hdrop
                  rcases hcases with ⟨rfl, hrhs'⟩ | ⟨hne, hrhs'⟩
                  · have hr_eq' : r' =
                        ⟨.chain r k, [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]⟩ := by
                      cases r'; simp only [ProdRule.mk.injEq] at *; exact ⟨hlhs', hrhs'⟩
                    rw [hr_eq'] at hcs' ⊢
                    cases hcs' with
                    | @cons c₀ _ _ _ hc₀ hrest =>
                        cases hrest with
                        | @cons c₁ _ _ _ hc₁ hnil =>
                            cases hnil
                            have hlt0 : c₀.size < sz := by
                              simp only [ParseTree.size_node, forestSize_cons,
                                forestSize_nil] at hsz; omega
                            have hlt1 : c₁.size < sz := by
                              simp only [ParseTree.size_node, forestSize_cons,
                                forestSize_nil] at hsz; omega
                            obtain ⟨hv₀, hy₀⟩ := hsym c₀ t₀ hlt0 hc₀
                            obtain ⟨hv₁, hy₁⟩ := hsym c₁ t₁ hlt1 hc₁
                            have hcol : collapseBinTree.collapseBinChain fb
                                (.node ⟨.chain r k, [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]⟩
                                  [c₀, c₁]) =
                                [collapseBinTree fb c₀, collapseBinTree fb c₁] := by
                              cases t₁ <;> simp [collapseBinTree.collapseBinChain, symToBinNT]
                            rw [hcol]
                            exact ⟨hdrop' ▸ .cons hv₀ (.cons hv₁ .nil), by simp [hy₀, hy₁]⟩
                  · have hr_eq' : r' =
                        ⟨.chain r k, [.nt (symToBinNT t₀), .nt (.chain r (k + 1))]⟩ := by
                      cases r'; simp only [ProdRule.mk.injEq] at *; exact ⟨hlhs', hrhs'⟩
                    rw [hr_eq'] at hcs' ⊢
                    cases hcs' with
                    | @cons c₀ _ _ _ hc₀ hrest =>
                        cases hrest with
                        | @cons c₁ _ _ _ hc₁ hnil =>
                            cases hnil
                            have hlt0 : c₀.size < sz := by
                              simp only [ParseTree.size_node, forestSize_cons,
                                forestSize_nil] at hsz; omega
                            have hlt1 : c₁.size < sz := by
                              simp only [ParseTree.size_node, forestSize_cons,
                                forestSize_nil] at hsz; omega
                            obtain ⟨hv₀, hy₀⟩ := hsym c₀ t₀ hlt0 hc₀
                            have hk2 : (k + 1) + 2 ≤ r.rhs.length := by
                              have hdlen := congrArg List.length hdrop'
                              rw [List.length_drop] at hdlen
                              cases rest' with
                              | nil => exact absurd rfl hne
                              | cons _ _ => simp at hdlen; omega
                            obtain ⟨hv₁, hy₁⟩ :=
                              (ih c₁.size hlt1).2 c₁ r (k + 1) le_rfl hr (by omega) hk2 hc₁
                            have hdrop_succ : r.rhs.drop k = t₀ :: r.rhs.drop (k + 1) := by
                              have h1 : (r.rhs.drop k).drop 1 = r.rhs.drop (k + 1) := by
                                rw [List.drop_drop]
                              rw [← h1, hdrop']
                              rfl
                            simp only [collapseBinTree.collapseBinChain]
                            exact ⟨hdrop_succ ▸ .cons hv₀ hv₁, by simp [hy₀, hy₁]⟩
  -- Injectivity of `collapseBinTree` / `collapseBinChain` by strong induction on `t1.size`.
  have hinj : ∀ (sz : ℕ),
      (∀ (t₁ t₂ : ParseTree (BinNT N T) T) (A : N), t₁.size ≤ sz →
        ValidTree (binarizeCFG G) t₁ (.nt (.orig A)) →
        ValidTree (binarizeCFG G) t₂ (.nt (.orig A)) →
        collapseBinTree fb t₁ = collapseBinTree fb t₂ → t₁ = t₂) ∧
      (∀ (t₁ t₂ : ParseTree (BinNT N T) T) (r : ProdRule N T) (k : ℕ), t₁.size ≤ sz →
        r ∈ G.rules → 1 ≤ k → k + 2 ≤ r.rhs.length →
        ValidTree (binarizeCFG G) t₁ (.nt (.chain r k)) →
        ValidTree (binarizeCFG G) t₂ (.nt (.chain r k)) →
        collapseBinTree.collapseBinChain fb t₁ = collapseBinTree.collapseBinChain fb t₂ →
        t₁ = t₂) := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | h sz ih =>
        have hsym_inj : ∀ (t₁ t₂ : ParseTree (BinNT N T) T) (s : ESym N T), t₁.size < sz →
            ValidTree (binarizeCFG G) t₁ (.nt (symToBinNT s)) →
            ValidTree (binarizeCFG G) t₂ (.nt (symToBinNT s)) →
            collapseBinTree fb t₁ = collapseBinTree fb t₂ → t₁ = t₂ := by
          intro t₁ t₂ s hlt h₁ h₂ hcol
          cases s with
          | nt B => exact (ih t₁.size hlt).1 t₁ t₂ B le_rfl h₁ h₂ hcol
          | term a =>
              obtain ⟨r₁, cs₁, rfl, hr₁, hl₁, hcs₁⟩ := validTree_nt_elim h₁
              obtain ⟨r₂, cs₂, rfl, hr₂, hl₂, hcs₂⟩ := validTree_nt_elim h₂
              have heq₁ := binarizeCFG_termWrap_rule hr₁ hl₁
              have heq₂ := binarizeCFG_termWrap_rule hr₂ hl₂
              rw [heq₁] at hcs₁; rw [heq₂] at hcs₂
              rcases hcs₁ with _ | ⟨hc₁, hn₁⟩
              cases hn₁; cases hc₁
              rcases hcs₂ with _ | ⟨hc₂, hn₂⟩
              cases hn₂; cases hc₂
              rw [heq₁, heq₂]
        have horig_shape : ∀ {r' : ProdRule (BinNT N T) T} {A : N},
            r' ∈ (binarizeCFG G).rules → r'.lhs = .orig A →
            (∃ a, r'.rhs = [.term a] ∧ ⟨A, [.term a]⟩ ∈ G.rules) ∨
            (∃ B, r'.rhs = [.nt (.orig B)] ∧ ⟨A, [.nt B]⟩ ∈ G.rules) ∨
            (∃ t₀ t₁, r'.rhs = [.nt (symToBinNT t₀), .nt (symToBinNT t₁)] ∧
              ⟨A, [t₀, t₁]⟩ ∈ G.rules) ∨
            (∃ r t₀, r ∈ G.rules ∧ r.lhs = A ∧ 3 ≤ r.rhs.length ∧
              r.rhs.head? = some t₀ ∧ r'.rhs = [.nt (symToBinNT t₀), .nt (.chain r 1)]) := by
          intro r' A hr' hlhs
          simp only [binarizeCFG, List.mem_append, List.mem_flatMap, List.mem_map] at hr'
          rcases hr' with ⟨r, hr, hr_bin⟩ | ⟨b, _, heq⟩
          · unfold binarizeRule at hr_bin
            cases hrhs : r.rhs with
            | nil => rw [hrhs] at hr_bin; cases hr_bin
            | cons s₀ tl =>
                cases tl with
                | nil =>
                    rw [hrhs] at hr_bin; simp only [List.mem_singleton] at hr_bin
                    rw [hr_bin] at hlhs
                    have hA : r.lhs = A := by cases hlhs; rfl
                    have hr_eq : r' = ⟨.orig A, [liftOrigSym s₀]⟩ := by rw [hr_bin, hA]
                    have hr_orig : ⟨A, [s₀]⟩ = r := by
                      cases r with | mk l rh =>
                      simp only [ProdRule.mk.injEq] at *; exact ⟨hA.symm, hrhs.symm⟩
                    cases s₀ with
                    | term a => exact Or.inl ⟨a, by rw [hr_eq]; rfl, hr_orig ▸ hr⟩
                    | nt B => exact Or.inr (Or.inl ⟨B, by rw [hr_eq]; rfl, hr_orig ▸ hr⟩)
                | cons s₁ rest =>
                    rw [hrhs] at hr_bin
                    have hsp := (binarizeTail_lhs_chain_spec (.orig r.lhs) r 0 (s₀ :: s₁ :: rest)
                      (fun _ _ h => by cases h) r' hr_bin).2 A hlhs
                    obtain ⟨horig, t₀, t₁, rest', hss, hcases⟩ := hsp
                    have hA : r.lhs = A := by cases horig; rfl
                    rcases hcases with ⟨rfl, hrhs'⟩ | ⟨hne, hrhs'⟩
                    · have hr_orig : ⟨A, [t₀, t₁]⟩ = r := by
                        cases r with | mk l rh =>
                        simp only [ProdRule.mk.injEq] at *
                        exact ⟨hA.symm, by rw [← hss, ← hrhs]⟩
                      exact Or.inr (Or.inr (Or.inl ⟨t₀, t₁, hrhs', hr_orig ▸ hr⟩))
                    · refine Or.inr (Or.inr (Or.inr ⟨r, t₀, hr, hA, ?_, ?_, hrhs'⟩))
                      · rw [hrhs, hss]; cases rest' with
                        | nil => exact absurd rfl hne
                        | cons _ _ => simp
                      · rw [hrhs, hss]; rfl
          · rw [← heq] at hlhs; cases hlhs
        -- Helper: compute `collapseBinTree` on each of the 4 shapes cleanly, showing the collapsed
        -- root rule determines the binarized rule uniquely!
        have hcol_orig : ∀ {r' : ProdRule (BinNT N T) T} {cs' : List (ParseTree (BinNT N T) T)}
            {A : N}, ValidTree (binarizeCFG G) (.node r' cs') (.nt (.orig A)) →
            ∃ (r_orig : ProdRule N T) (cs_orig : List (ParseTree N T)),
              collapseBinTree fb (.node r' cs') = .node r_orig cs_orig ∧
              r_orig.lhs = A ∧
              ((∃ a, r' = ⟨.orig A, [.term a]⟩ ∧ cs' = [.leaf a] ∧ r_orig = ⟨A, [.term a]⟩) ∨
               (∃ B c₀, r' = ⟨.orig A, [.nt (.orig B)]⟩ ∧ cs' = [c₀] ∧
                 r_orig = ⟨A, [.nt B]⟩ ∧ cs_orig = [collapseBinTree fb c₀]) ∨
               (∃ t₀ t₁ c₀ c₁, r' = ⟨.orig A, [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]⟩ ∧
                 cs' = [c₀, c₁] ∧ r_orig = ⟨A, [t₀, t₁]⟩ ∧
                 cs_orig = [collapseBinTree fb c₀, collapseBinTree fb c₁]) ∨
               (∃ r t₀ c₀ c₁, r ∈ G.rules ∧ r.lhs = A ∧ 3 ≤ r.rhs.length ∧
                 r.rhs.head? = some t₀ ∧
                 r' = ⟨.orig A, [.nt (symToBinNT t₀), .nt (.chain r 1)]⟩ ∧
                 cs' = [c₀, c₁] ∧ r_orig = r ∧
                 cs_orig = collapseBinTree fb c₀ :: collapseBinTree.collapseBinChain fb c₁)) := by
          intro r' cs' A h
          obtain ⟨r'', cs'', hteq, hr', hlhs', hcs'⟩ := validTree_nt_elim h
          obtain ⟨rfl, rfl⟩ := ParseTree.node.inj hteq
          rcases horig_shape hr' hlhs' with
            ⟨a, hrhs', _⟩ | ⟨B, hrhs', _⟩ | ⟨t₀, t₁, hrhs', _⟩ |
            ⟨r, t₀, hr, hlhs, h3, hhd, hrhs'⟩
          · have hreq : r' = ⟨.orig A, [.term a]⟩ := by
              cases r'; simp only [ProdRule.mk.injEq] at *; exact ⟨hlhs', hrhs'⟩
            subst hreq
            rcases hcs' with _ | ⟨c₀, hn⟩
            cases hn; cases c₀
            exact ⟨⟨A, [.term a]⟩, [.leaf a], by simp [collapseBinTree], rfl,
              Or.inl ⟨a, rfl, rfl, rfl⟩⟩
          · have hreq : r' = ⟨.orig A, [.nt (.orig B)]⟩ := by
              cases r'; simp only [ProdRule.mk.injEq] at *; exact ⟨hlhs', hrhs'⟩
            subst hreq
            rcases hcs' with _ | ⟨c₀, hn⟩
            cases hn
            exact ⟨⟨A, [.nt B]⟩, [collapseBinTree fb _], by simp [collapseBinTree], rfl,
              Or.inr (Or.inl ⟨B, _, rfl, rfl, rfl, rfl⟩)⟩
          · have hreq : r' = ⟨.orig A, [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]⟩ := by
              cases r'; simp only [ProdRule.mk.injEq] at *; exact ⟨hlhs', hrhs'⟩
            subst hreq
            cases hcs' with
            | @cons a₀ _ _ _ _ hrc =>
              cases hrc with
              | @cons a₁ _ _ _ _ hn =>
                cases hn
                have hcol : collapseBinTree fb
                    (.node ⟨.orig A, [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]⟩ [a₀, a₁]) =
                    .node ⟨A, [t₀, t₁]⟩ [collapseBinTree fb a₀, collapseBinTree fb a₁] := by
                  cases t₀ <;> cases t₁ <;> rfl
                exact ⟨⟨A, [t₀, t₁]⟩, [collapseBinTree fb a₀, collapseBinTree fb a₁], hcol, rfl,
                  Or.inr (Or.inr (Or.inl ⟨t₀, t₁, a₀, a₁, rfl, rfl, rfl, rfl⟩))⟩
          · have hreq : r' = ⟨.orig A, [.nt (symToBinNT t₀), .nt (.chain r 1)]⟩ := by
              cases r'; simp only [ProdRule.mk.injEq] at *; exact ⟨hlhs', hrhs'⟩
            subst hreq
            rcases hcs' with _ | ⟨c₀, hrc⟩
            rcases hrc with _ | ⟨c₁, hn⟩
            cases hn
            exact ⟨r, collapseBinTree fb _ :: collapseBinTree.collapseBinChain fb _,
              by simp [collapseBinTree], hlhs,
              Or.inr (Or.inr (Or.inr ⟨r, t₀, _, _, hr, hlhs, h3, hhd, rfl, rfl, rfl, rfl⟩))⟩
        constructor
        · intro t₁ t₂ A hsz h₁ h₂ hcol
          obtain ⟨r₁, cs₁, rfl, hr₁, hl₁, hcs₁⟩ := validTree_nt_elim h₁
          obtain ⟨r₂, cs₂, rfl, hr₂, hl₂, hcs₂⟩ := validTree_nt_elim h₂
          obtain ⟨ro₁, co₁, hc₁, _, hs₁⟩ := hcol_orig h₁
          obtain ⟨ro₂, co₂, hc₂, _, hs₂⟩ := hcol_orig h₂
          rw [hc₁, hc₂] at hcol
          obtain ⟨hro, hco⟩ := ParseTree.node.inj hcol
          subst hro
          rcases hs₁ with
            ⟨a₁, hr₁e, hcs₁e, hro₁⟩ | ⟨B₁, c₁, hr₁e, hcs₁e, hro₁, hco₁⟩ |
            ⟨t₁₀, t₁₁, c₁₀, c₁₁, hr₁e, hcs₁e, hro₁, hco₁⟩ |
            ⟨r₁g, t₁₀, c₁₀, c₁₁, hr₁g, _, h3₁, hhd₁, hr₁e, hcs₁e, hro₁, hco₁⟩ <;>
          rcases hs₂ with
            ⟨a₂, hr₂e, hcs₂e, hro₂⟩ | ⟨B₂, c₂, hr₂e, hcs₂e, hro₂, hco₂⟩ |
            ⟨t₂₀, t₂₁, c₂₀, c₂₁, hr₂e, hcs₂e, hro₂, hco₂⟩ |
            ⟨r₂g, t₂₀, c₂₀, c₂₁, hr₂g, _, h3₂, hhd₂, hr₂e, hcs₂e, hro₂, hco₂⟩
          · have heq := hro₁.symm.trans hro₂
            simp only [ProdRule.mk.injEq, List.cons.injEq,
              Earley70ChartItemsCore.Symbol.term.injEq] at heq
            obtain ⟨_, rfl, _⟩ := heq
            rw [hr₁e, hr₂e, hcs₁e, hcs₂e]
          · have heq := hro₁.symm.trans hro₂; cases heq
          · have heq := hro₁.symm.trans hro₂; cases heq
          · have heq := hro₁.symm.trans hro₂; rw [← heq] at h3₂; simp at h3₂
          · have heq := hro₁.symm.trans hro₂; cases heq
          · have heq := hro₁.symm.trans hro₂
            simp only [ProdRule.mk.injEq, List.cons.injEq,
              Earley70ChartItemsCore.Symbol.nt.injEq] at heq
            obtain ⟨_, rfl, _⟩ := heq
            rw [hr₁e, hcs₁e] at hcs₁ hsz
            rw [hr₂e, hcs₂e] at hcs₂
            rw [hco₁, hco₂] at hco
            rcases hcs₁ with _ | ⟨hv₁, _⟩
            rcases hcs₂ with _ | ⟨hv₂, _⟩
            have hlt : c₁.size < sz := by
              simp only [ParseTree.size_node, forestSize_cons, forestSize_nil] at hsz; omega
            have heqc := (ih c₁.size hlt).1 c₁ c₂ B₁ le_rfl hv₁ hv₂ (List.cons.inj hco).1
            rw [hr₁e, hr₂e, hcs₁e, hcs₂e, heqc]
          · have heq := hro₁.symm.trans hro₂; cases heq
          · have heq := hro₁.symm.trans hro₂; rw [← heq] at h3₂; simp at h3₂
          · have heq := hro₁.symm.trans hro₂; cases heq
          · have heq := hro₁.symm.trans hro₂; cases heq
          · have heq := hro₁.symm.trans hro₂
            simp only [ProdRule.mk.injEq, List.cons.injEq] at heq
            obtain ⟨_, rfl, rfl, _⟩ := heq
            rw [hr₁e, hcs₁e] at hcs₁ hsz
            rw [hr₂e, hcs₂e] at hcs₂
            rw [hco₁, hco₂] at hco
            rcases hcs₁ with _ | ⟨hv₁₀, hr'⟩; rcases hr' with _ | ⟨hv₁₁, _⟩
            rcases hcs₂ with _ | ⟨hv₂₀, hr''⟩; rcases hr'' with _ | ⟨hv₂₁, _⟩
            have hlt0 : c₁₀.size < sz := by
              simp only [ParseTree.size_node, forestSize_cons, forestSize_nil] at hsz; omega
            have hlt1 : c₁₁.size < sz := by
              simp only [ParseTree.size_node, forestSize_cons, forestSize_nil] at hsz; omega
            have heq0 := hsym_inj c₁₀ c₂₀ t₁₀ hlt0 hv₁₀ hv₂₀ (List.cons.inj hco).1
            have heq1 := hsym_inj c₁₁ c₂₁ t₁₁ hlt1 hv₁₁ hv₂₁
              (List.cons.inj (List.cons.inj hco).2).1
            rw [hr₁e, hr₂e, hcs₁e, hcs₂e, heq0, heq1]
          · have heq := hro₁.symm.trans hro₂; rw [← heq] at h3₂; simp at h3₂
          · have heq := hro₁.symm.trans hro₂; rw [heq] at h3₁; simp at h3₁
          · have heq := hro₁.symm.trans hro₂; rw [heq] at h3₁; simp at h3₁
          · have heq := hro₁.symm.trans hro₂; rw [heq] at h3₁; simp at h3₁
          · have heq := hro₁.symm.trans hro₂
            subst heq
            rw [hhd₁] at hhd₂; cases hhd₂
            rw [hr₁e, hcs₁e] at hcs₁ hsz
            rw [hr₂e, hcs₂e] at hcs₂
            rw [hco₁, hco₂] at hco
            rcases hcs₁ with _ | ⟨hv₁₀, hr'⟩; rcases hr' with _ | ⟨hv₁₁, _⟩
            rcases hcs₂ with _ | ⟨hv₂₀, hr''⟩; rcases hr'' with _ | ⟨hv₂₁, _⟩
            have hlt0 : c₁₀.size < sz := by
              simp only [ParseTree.size_node, forestSize_cons, forestSize_nil] at hsz; omega
            have hlt1 : c₁₁.size < sz := by
              simp only [ParseTree.size_node, forestSize_cons, forestSize_nil] at hsz; omega
            have heq0 := hsym_inj c₁₀ c₂₀ t₁₀ hlt0 hv₁₀ hv₂₀ (List.cons.inj hco).1
            have heq1 := (ih c₁₁.size hlt1).2 c₁₁ c₂₁ r₁g 1 le_rfl hr₁g le_rfl h3₁
              hv₁₁ hv₂₁ (List.cons.inj hco).2
            rw [hr₁e, hr₂e, hcs₁e, hcs₂e, heq0, heq1]
        · intro t₁ t₂ r k hsz hr hk1 hklen h₁ h₂ hcol
          obtain ⟨r₁, cs₁, rfl, hr₁, hl₁, hcs₁⟩ := validTree_nt_elim h₁
          obtain ⟨r₂, cs₂, rfl, hr₂, hl₂, hcs₂⟩ := validTree_nt_elim h₂
          have hget_sp : ∀ {r' : ProdRule (BinNT N T) T},
              r' ∈ (binarizeCFG G).rules → r'.lhs = .chain r k →
              ∃ t₀ t₁ rest', r.rhs.drop k = t₀ :: t₁ :: rest' ∧
                ((rest' = [] ∧ r'.rhs = [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]) ∨
                 (rest' ≠ [] ∧
                   r'.rhs = [.nt (symToBinNT t₀), .nt (.chain r (k + 1))])) := by
            intro r' hr' hl'
            simp only [binarizeCFG, List.mem_append, List.mem_flatMap, List.mem_map] at hr'
            rcases hr' with ⟨r₀, _, hr₀⟩ | ⟨b, _, heq⟩
            · unfold binarizeRule at hr₀
              cases h0 : r₀.rhs with
              | nil => rw [h0] at hr₀; cases hr₀
              | cons a₀ tl₀ =>
                  cases tl₀ with
                  | nil =>
                      rw [h0] at hr₀; simp at hr₀
                      rw [hr₀] at hl'; cases hl'
                  | cons a₁ rest₀ =>
                      rw [h0] at hr₀
                      have hsp := (binarizeTail_lhs_chain_spec (.orig r₀.lhs) r₀ 0
                        (a₀ :: a₁ :: rest₀) (fun _ _ h => by cases h) r' hr₀).1 r k hl'
                      obtain ⟨rfl, _, t₀, t₁, rest', hd, hc⟩ := hsp
                      exact ⟨t₀, t₁, rest', by simpa [h0] using hd, hc⟩
            · rw [← heq] at hl'; cases hl'
          obtain ⟨t₀, t₁, rest', hdrop₁, hc₁⟩ := hget_sp hr₁ hl₁
          obtain ⟨t₀', t₁', rest'', hdrop₂, hc₂⟩ := hget_sp hr₂ hl₂
          rw [hdrop₁] at hdrop₂
          simp only [List.cons.injEq] at hdrop₂
          obtain ⟨rfl, rfl, rfl⟩ := hdrop₂
          have hr_eq : r₁ = r₂ := by
            cases r₁; cases r₂
            simp only [ProdRule.mk.injEq] at *
            refine ⟨hl₁.trans hl₂.symm, ?_⟩
            rcases hc₁ with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rcases hc₂ with ⟨h2, h3⟩ | ⟨h2, h3⟩
            · exact h1.trans h3.symm
            · exact absurd h0 h2
            · exact absurd h2 h0
            · exact h1.trans h3.symm
          subst hr_eq
          rcases hc₁ with ⟨rfl, hrhs'⟩ | ⟨hne, hrhs'⟩
          · have hreq : r₁ = ⟨.chain r k, [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]⟩ := by
              cases r₁; simp only [ProdRule.mk.injEq] at *; exact ⟨hl₁, hrhs'⟩
            subst hreq
            cases hcs₁ with
            | @cons a₁₀ _ _ _ c₁₀ hr' =>
              cases hr' with
              | @cons a₁₁ _ _ _ c₁₁ hn₁ =>
                cases hn₁
                cases hcs₂ with
                | @cons a₂₀ _ _ _ c₂₀ hr'' =>
                  cases hr'' with
                  | @cons a₂₁ _ _ _ c₂₁ hn₂ =>
                    cases hn₂
                    have hcol1 : collapseBinTree.collapseBinChain fb
                        (.node ⟨.chain r k, [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]⟩ [a₁₀, a₁₁]) =
                        [collapseBinTree fb a₁₀, collapseBinTree fb a₁₁] := by
                      cases t₀ <;> cases t₁ <;> rfl
                    have hcol2 : collapseBinTree.collapseBinChain fb
                        (.node ⟨.chain r k, [.nt (symToBinNT t₀), .nt (symToBinNT t₁)]⟩ [a₂₀, a₂₁]) =
                        [collapseBinTree fb a₂₀, collapseBinTree fb a₂₁] := by
                      cases t₀ <;> cases t₁ <;> rfl
                    rw [hcol1, hcol2] at hcol
                    have hlt0 : a₁₀.size < sz := by
                      simp only [ParseTree.size_node, forestSize_cons, forestSize_nil] at hsz; omega
                    have hlt1 : a₁₁.size < sz := by
                      simp only [ParseTree.size_node, forestSize_cons, forestSize_nil] at hsz; omega
                    have heq0 := hsym_inj a₁₀ a₂₀ t₀ hlt0 c₁₀ c₂₀ (List.cons.inj hcol).1
                    have heq1 := hsym_inj a₁₁ a₂₁ t₁ hlt1 c₁₁ c₂₁
                      (List.cons.inj (List.cons.inj hcol).2).1
                    rw [heq0, heq1]
          · have hreq : r₁ = ⟨.chain r k, [.nt (symToBinNT t₀), .nt (.chain r (k + 1))]⟩ := by
              cases r₁; simp only [ProdRule.mk.injEq] at *; exact ⟨hl₁, hrhs'⟩
            subst hreq
            cases hcs₁ with
            | @cons a₁₀ _ _ _ c₁₀ hr' =>
              cases hr' with
              | @cons a₁₁ _ _ _ c₁₁ hn₁ =>
                cases hn₁
                cases hcs₂ with
                | @cons a₂₀ _ _ _ c₂₀ hr'' =>
                  cases hr'' with
                  | @cons a₂₁ _ _ _ c₂₁ hn₂ =>
                    cases hn₂
                    simp only [collapseBinTree.collapseBinChain] at hcol
                    have hlt0 : a₁₀.size < sz := by
                      simp only [ParseTree.size_node, forestSize_cons, forestSize_nil] at hsz; omega
                    have hlt1 : a₁₁.size < sz := by
                      simp only [ParseTree.size_node, forestSize_cons, forestSize_nil] at hsz; omega
                    have hk2 : (k + 1) + 2 ≤ r.rhs.length := by
                      have hdlen := congrArg List.length hdrop₁
                      rw [List.length_drop] at hdlen
                      cases rest' with
                      | nil => exact absurd rfl hne
                      | cons _ _ => simp at hdlen; omega
                    have heq0 := hsym_inj a₁₀ a₂₀ t₀ hlt0 c₁₀ c₂₀ (List.cons.inj hcol).1
                    have heq1 := (ih a₁₁.size hlt1).2 a₁₁ a₂₁ r (k + 1) le_rfl hr (by omega) hk2
                      c₁₁ c₂₁ (List.cons.inj hcol).2
                    rw [heq0, heq1]
  exact ⟨fun ht => (hsound _).1 _ _ le_rfl ht, fun h₁ h₂ hc => (hinj _).1 _ _ _ le_rfl h₁ h₂ hc⟩

/-! ### Step 3: Unit-Rule Elimination -/

section ElimUnits

variable {M : Type}

/-- One unit-rule transition `A -> B` in `G`. -/
def UnitStep (G : EarleyCFG M T) (A B : M) : Prop :=
  ⟨A, [.nt B]⟩ ∈ G.rules

/-- Reflexive-transitive closure of unit-rule transitions `A =>*_U B`. -/
def UnitReach (G : EarleyCFG M T) (A B : M) : Prop :=
  Relation.ReflTransGen (UnitStep G) A B

/-- Boolean test checking whether a production rule is non-unit (`rhs` is not `[nt _]`). -/
def isNonUnit (r : ProdRule M T) : Bool :=
  match r.rhs with
  | [.nt _] => false
  | _ => true

/-- Unit-rule elimination grammar `elimUnitsCFG G`. -/
noncomputable def elimUnitsCFG (G : EarleyCFG M T) : EarleyCFG M T where
  start := G.start
  rules :=
    ((G.rules.map ProdRule.lhs).dedup.flatMap fun A =>
      ((G.rules.filter isNonUnit).filter fun r => decide (UnitReach G A r.lhs)).map fun r =>
        ⟨A, r.rhs⟩).dedup

/-- Membership characterization for `(elimUnitsCFG G).rules`. -/
theorem mem_elimUnitsCFG_rules {G : EarleyCFG M T} {r : ProdRule M T} :
    r ∈ (elimUnitsCFG G).rules ↔
      r.lhs ∈ G.rules.map ProdRule.lhs ∧
      ∃ r₀ ∈ G.rules, isNonUnit r₀ = true ∧ UnitReach G r.lhs r₀.lhs ∧ r.rhs = r₀.rhs := by
  simp only [elimUnitsCFG, List.mem_dedup, List.mem_flatMap, List.mem_map, List.mem_filter,
    decide_eq_true_eq]
  constructor
  · rintro ⟨A, hA, r₀, ⟨⟨hr₀, hnu⟩, hreach⟩, hreq⟩
    subst hreq
    exact ⟨hA, r₀, hr₀, hnu, hreach, rfl⟩
  · rintro ⟨hA, r₀, hr₀, hnu, hreach, hrhs⟩
    refine ⟨r.lhs, hA, r₀, ⟨⟨hr₀, hnu⟩, hreach⟩, ?_⟩
    cases r with | mk l rh => exact congrArg (ProdRule.mk l) hrhs.symm

/-- If every rule of `G` is terminal, binary, or unit, then `elimUnitsCFG G` is in CNF. -/
theorem elimUnitsCFG_isCNF {G : EarleyCFG M T}
    (hforms : ∀ r ∈ G.rules,
      (∃ a, r.rhs = [.term a]) ∨ (∃ B C, r.rhs = [.nt B, .nt C]) ∨ (∃ B, r.rhs = [.nt B])) :
    IsCNF (elimUnitsCFG G) := by
  intro r hr
  obtain ⟨_, r₀, hr₀, hnu, _, hrhs⟩ := mem_elimUnitsCFG_rules.mp hr
  rcases hforms r₀ hr₀ with ⟨a, h⟩ | ⟨B, C, h⟩ | ⟨B, h⟩
  · exact Or.inl ⟨a, hrhs.trans h⟩
  · exact Or.inr ⟨B, C, hrhs.trans h⟩
  · rw [isNonUnit, h] at hnu; cases hnu

/-- `lhsFinset (elimUnitsCFG G)` is a subset of `lhsFinset G`. -/
theorem lhsFinset_elimUnitsCFG_subset (G : EarleyCFG M T) :
    lhsFinset (elimUnitsCFG G) ⊆ lhsFinset G := by
  intro A hA
  rw [lhsFinset, List.mem_toFinset, List.mem_map] at hA ⊢
  obtain ⟨r, hr, rfl⟩ := hA
  have hmem := (mem_elimUnitsCFG_rules.mp hr).1
  rw [List.mem_map] at hmem
  exact hmem

/-- Rule count bound for `elimUnitsCFG G`: at most `G.rules.length ^ 2`. -/
theorem elimUnitsCFG_rules_length_le (G : EarleyCFG M T) :
    (elimUnitsCFG G).rules.length ≤ G.rules.length * G.rules.length := by
  have hded : ∀ {α : Type} [DecidableEq α] (xs : List α), xs.dedup.length ≤ xs.length :=
    fun xs => List.Sublist.length_le (List.dedup_sublist xs)
  change ((G.rules.map ProdRule.lhs).dedup.flatMap fun A =>
      ((G.rules.filter isNonUnit).filter fun r => decide (UnitReach G A r.lhs)).map fun r =>
        (⟨A, r.rhs⟩ : ProdRule M T)).dedup.length ≤ G.rules.length * G.rules.length
  refine Nat.le_trans (hded _) ?_
  have hflat : ∀ (xs : List M),
      (xs.flatMap fun A =>
        ((G.rules.filter isNonUnit).filter fun r => decide (UnitReach G A r.lhs)).map fun r =>
          (⟨A, r.rhs⟩ : ProdRule M T)).length ≤ xs.length * G.rules.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons A tl ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
        have h1 : ((G.rules.filter isNonUnit).filter fun r => decide (UnitReach G A r.lhs)).length ≤
            G.rules.length :=
          Nat.le_trans (List.length_filter_le ..) (List.length_filter_le ..)
        calc _ ≤ G.rules.length + tl.length * G.rules.length := by omega
          _ = (tl.length + 1) * G.rules.length := by ring
  refine Nat.le_trans (hflat _) ?_
  have hlen : (G.rules.map ProdRule.lhs).dedup.length ≤ G.rules.length := by
    calc (G.rules.map ProdRule.lhs).dedup.length
        ≤ (G.rules.map ProdRule.lhs).length := hded _
      _ = G.rules.length := List.length_map ..
  exact Nat.mul_le_mul_right G.rules.length hlen

/-- Valid unit-rule chain `A -> ... -> B` represented as a concrete list of intermediate states. -/
inductive IsUnitChain (G : EarleyCFG M T) : M → M → List M → Prop where
  | nil (A : M) : IsUnitChain G A A []
  | cons {A B C : M} {ps : List M} (hstep : UnitStep G A B) (hrest : IsUnitChain G B C ps) :
      IsUnitChain G A C (B :: ps)

/-- Every `UnitReach G A B` is witnessed by a concrete `IsUnitChain G A B ps`. -/
theorem unitReach_exists_chain {G : EarleyCFG M T} {A B : M} (h : UnitReach G A B) :
    ∃ ps : List M, IsUnitChain G A B ps := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .nil B⟩
  | @head x y hxy _ ih =>
      obtain ⟨ps, hps⟩ := ih
      exact ⟨y :: ps, .cons hxy hps⟩

/-- Wrap a parse tree `core` rooted at `B` in unit-rule nodes along `A :: ps`. -/
def wrapUnitChain (A : M) : List M → ParseTree M T → ParseTree M T
  | [], core => core
  | B :: ps, core => .node ⟨A, [.nt B]⟩ [wrapUnitChain B ps core]

/-- Wrapping in unit nodes preserves yield. -/
theorem wrapUnitChain_yield (A : M) (ps : List M) (core : ParseTree M T) :
    (wrapUnitChain A ps core).yield = core.yield := by
  induction ps generalizing A with
  | nil => rfl
  | cons B ps ih => simp [wrapUnitChain, ih]

/-- Wrapping a valid tree for `B` along a valid unit chain `IsUnitChain G A B ps` yields a valid
tree for `A` in `G`. -/
theorem wrapUnitChain_valid {G : EarleyCFG M T} {A B : M} {ps : List M}
    (hch : IsUnitChain G A B ps) {core : ParseTree M T} (hcore : ValidTree G core (.nt B)) :
    ValidTree G (wrapUnitChain A ps core) (.nt A) := by
  induction hch with
  | nil _ => exact hcore
  | cons hstep _ ih =>
      exact .node hstep (.cons (ih hcore) .nil)

/-- Strip all leading unit-rule nodes `node { lhs := _, rhs := [nt _] } [c]` from a parse tree. -/
def stripLeadingUnits : ParseTree M T → ParseTree M T
  | .node ⟨_, [.nt _]⟩ [c] => stripLeadingUnits c
  | t => t

/-- Stripping leading unit nodes from `wrapUnitChain A ps (node r cs)` recovers `node r cs`
whenever `r` is non-unit. -/
theorem stripLeadingUnits_wrapUnitChain (A : M) (ps : List M) (r : ProdRule M T)
    (hnu : isNonUnit r = true) (cs : List (ParseTree M T)) :
    stripLeadingUnits (wrapUnitChain A ps (.node r cs)) = .node r cs := by
  induction ps generalizing A with
  | nil =>
      cases r with
      | mk lhs rhs =>
          cases rhs with
          | nil => rfl
          | cons s tl =>
              cases s with
              | term _ => rfl
              | nt _ =>
                  cases tl with
                  | nil => simp [isNonUnit] at hnu
                  | cons _ _ => rfl
  | cons B ps ih =>
      simpa [wrapUnitChain, stripLeadingUnits] using ih B

/-- Forward parse-tree translation from `G` to `elimUnitsCFG G`. -/
theorem elimUnitsCFG_tree_fwd {G : EarleyCFG M T} :
    ∀ {t : ParseTree M T} {A : M},
      ValidTree G t (.nt A) →
      ∃ u : ParseTree M T, ValidTree (elimUnitsCFG G) u (.nt A) ∧ u.yield = t.yield := by
  have hmain : ∀ (sz : ℕ) (t : ParseTree M T) (A : M), t.size ≤ sz →
      ValidTree G t (.nt A) →
      ∃ u : ParseTree M T, ValidTree (elimUnitsCFG G) u (.nt A) ∧ u.yield = t.yield := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | h sz ih =>
        intro t A hsz ht
        cases ht with
        | @node r cs hr hcs =>
            by_cases hnu : isNonUnit r = true
            · have hfor : ∀ {xs : List (ParseTree M T)} {syms : List (ESym M T)},
                  ValidForest G xs syms →
                  forestSize xs < sz →
                  ∃ us, ValidForest (elimUnitsCFG G) us syms ∧ forestYield us = forestYield xs := by
                intro xs syms hfl hfsz
                induction hfl with
                | nil => exact ⟨[], .nil, rfl⟩
                | @cons x s xs' syms' hx _ ih' =>
                    rw [forestSize_cons] at hfsz
                    obtain ⟨us, hus, hy⟩ := ih' (by omega)
                    cases s with
                    | term a =>
                        cases hx
                        exact ⟨.leaf a :: us, .cons (.leaf a) hus, by simp [hy]⟩
                    | nt B =>
                        obtain ⟨u, hu, huy⟩ := ih x.size (by omega) x B le_rfl hx
                        exact ⟨u :: us, .cons hu hus, by simp [huy, hy]⟩
              have hfsz : forestSize cs < sz := by simp only [ParseTree.size_node] at hsz; omega
              obtain ⟨us, hus, hy⟩ := hfor hcs hfsz
              have hrmem : r ∈ (elimUnitsCFG G).rules :=
                mem_elimUnitsCFG_rules.mpr
                  ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, r, hr, hnu, .refl, rfl⟩
              exact ⟨.node r us, .node hrmem hus, by simpa using hy⟩
            · -- `r` is a unit rule `r = { lhs := A, rhs := [.nt B] }`.
              cases hrhs : r.rhs with
              | nil => simp [isNonUnit, hrhs] at hnu
              | cons s tl =>
                  cases s with
                  | term _ => simp [isNonUnit, hrhs] at hnu
                  | nt B =>
                      cases tl with
                      | cons _ _ => simp [isNonUnit, hrhs] at hnu
                      | nil =>
                          rw [hrhs] at hcs
                          cases hcs with
                          | @cons c _ _ _ hc hnil =>
                              cases hnil
                              have hlt : c.size < sz := by
                                simp only [ParseTree.size_node, forestSize_cons,
                                  forestSize_nil] at hsz; omega
                              obtain ⟨u, hu, huy⟩ := ih c.size hlt c B le_rfl hc
                              obtain ⟨ru, us, rfl, hru, hlu, hus⟩ := validTree_nt_elim hu
                              obtain ⟨_, r₀, hr₀, hnu₀, hreach, hrhs₀⟩ :=
                                mem_elimUnitsCFG_rules.mp hru
                              have hstep : UnitStep G r.lhs B := by
                                have hreq : ⟨r.lhs, [.nt B]⟩ = r := by
                                  cases r with | mk l rh => exact congrArg (ProdRule.mk l) hrhs.symm
                                exact hreq ▸ hr
                              have hreach' : UnitReach G r.lhs r₀.lhs :=
                                Relation.ReflTransGen.head hstep (hlu ▸ hreach)
                              have hrmem' : ⟨r.lhs, ru.rhs⟩ ∈ (elimUnitsCFG G).rules :=
                                mem_elimUnitsCFG_rules.mpr
                                  ⟨List.mem_map.mpr ⟨r, hr, rfl⟩, r₀, hr₀, hnu₀, hreach', hrhs₀⟩
                              exact ⟨.node ⟨r.lhs, ru.rhs⟩ us, .node hrmem' hus, by
                                simpa using huy⟩
  intro t A ht
  exact hmain t.size t A le_rfl ht

/-- Noncomputable expansion of a parse tree in `elimUnitsCFG G` back into `G` by reinstating a
chosen unit chain above each non-unit production. -/
noncomputable def expandUnitTree (G : EarleyCFG M T) : ParseTree M T → ParseTree M T
  | .leaf a => .leaf a
  | .node r cs =>
      if h : ∃ (B : M) (ps : List M),
          IsUnitChain G r.lhs B ps ∧ ⟨B, r.rhs⟩ ∈ G.rules ∧ isNonUnit ⟨B, r.rhs⟩ = true then
        let B := Classical.choose h
        let ps := Classical.choose (Classical.choose_spec h)
        wrapUnitChain r.lhs ps (.node ⟨B, r.rhs⟩ (cs.map (expandUnitTree G)))
      else
        .node r (cs.map (expandUnitTree G))

/-- `expandUnitTree G` preserves terminal yield. -/
theorem expandUnitTree_yield (G : EarleyCFG M T) :
    ∀ t : ParseTree M T, (expandUnitTree G t).yield = t.yield
  | .leaf _ => by unfold expandUnitTree; rfl
  | .node r cs => by
      have hfor : ∀ (xs : List (ParseTree M T)),
          (∀ x ∈ xs, (expandUnitTree G x).yield = x.yield) →
          forestYield (xs.map (expandUnitTree G)) = forestYield xs := by
        intro xs ih
        induction xs with
        | nil => rfl
        | cons c tl iht =>
            simp only [List.map_cons, forestYield_cons, ih c (List.mem_cons_self ..),
              iht (fun x hx => ih x (List.mem_cons_of_mem c hx))]
      have hf := hfor cs (fun x _ => expandUnitTree_yield G x)
      unfold expandUnitTree
      split_ifs
      · rw [wrapUnitChain_yield]; simpa using hf
      · simpa using hf

/-- `expandUnitTree G` maps every valid parse tree of `elimUnitsCFG G` to a valid tree of `G`. -/
theorem expandUnitTree_valid {G : EarleyCFG M T} :
    ∀ {t : ParseTree M T} {sym : ESym M T},
      ValidTree (elimUnitsCFG G) t sym → ValidTree G (expandUnitTree G t) sym
  | .leaf a, _, .leaf _ => by unfold expandUnitTree; exact .leaf a
  | .node r cs, _, .node hr hcs => by
      obtain ⟨_, r₀, hr₀, hnu₀, hreach, hrhs₀⟩ := mem_elimUnitsCFG_rules.mp hr
      obtain ⟨ps₀, hch₀⟩ := unitReach_exists_chain hreach
      have hex : ∃ (B : M) (ps : List M),
          IsUnitChain G r.lhs B ps ∧ ⟨B, r.rhs⟩ ∈ G.rules ∧ isNonUnit ⟨B, r.rhs⟩ = true := by
        have hreq : ⟨r₀.lhs, r.rhs⟩ = r₀ := by cases r₀; simp [hrhs₀]
        exact ⟨r₀.lhs, ps₀, hch₀, hreq ▸ hr₀, hreq ▸ hnu₀⟩
      unfold expandUnitTree
      simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      have hfor : ∀ {xs : List (ParseTree M T)} {syms : List (ESym M T)},
          ValidForest (elimUnitsCFG G) xs syms →
          (∀ x ∈ xs, ∀ s, ValidTree (elimUnitsCFG G) x s →
            ValidTree G (expandUnitTree G x) s) →
          ValidForest G (xs.map (expandUnitTree G)) syms := by
        intro xs syms hfl ih
        induction hfl with
        | nil => exact .nil
        | cons hx _ ih' =>
            exact .cons (ih _ (List.mem_cons_self ..) _ hx)
              (ih' (fun y hy => ih y (List.mem_cons_of_mem _ hy)))
      have hcs' := hfor hcs (fun x _ s hx => expandUnitTree_valid hx)
      exact wrapUnitChain_valid hspec.1 (.node hspec.2.1 hcs')

/-- `expandUnitTree G` is injective on valid parse trees of `elimUnitsCFG G`. -/
theorem expandUnitTree_injective {G : EarleyCFG M T} :
    ∀ {t₁ t₂ : ParseTree M T} {sym : ESym M T},
      ValidTree (elimUnitsCFG G) t₁ sym →
      ValidTree (elimUnitsCFG G) t₂ sym →
      expandUnitTree G t₁ = expandUnitTree G t₂ → t₁ = t₂
  | .leaf _, .leaf _, _, .leaf _, h₂, _ => by cases h₂; rfl
  | .leaf _, .node _ _, _, .leaf _, h₂, _ => by cases h₂
  | .node _ _, .leaf _, _, h₁, .leaf _, _ => by cases h₁
  | .node r₁ cs₁, .node r₂ cs₂, _, .node hr₁ hcs₁, h₂, heq => by
      obtain ⟨r₂', cs₂', h2eq, hr₂, hl₂, hcs₂⟩ := validTree_nt_elim h₂
      obtain ⟨rfl, rfl⟩ := ParseTree.node.inj h2eq
      have hexOf : ∀ {r : ProdRule M T}, r ∈ (elimUnitsCFG G).rules →
          ∃ (B : M) (ps : List M),
            IsUnitChain G r.lhs B ps ∧ ⟨B, r.rhs⟩ ∈ G.rules ∧ isNonUnit ⟨B, r.rhs⟩ = true := by
        intro r hr
        obtain ⟨_, r₀, hr₀, hnu₀, hreach, hrhs₀⟩ := mem_elimUnitsCFG_rules.mp hr
        obtain ⟨ps₀, hch₀⟩ := unitReach_exists_chain hreach
        have hreq : ⟨r₀.lhs, r.rhs⟩ = r₀ := by cases r₀; simp [hrhs₀]
        exact ⟨r₀.lhs, ps₀, hch₀, hreq ▸ hr₀, hreq ▸ hnu₀⟩
      have hex₁ := hexOf hr₁
      have hex₂ := hexOf hr₂
      unfold expandUnitTree at heq
      simp only [hex₁, hex₂, ↓reduceDIte] at heq
      have hstrip := congrArg stripLeadingUnits heq
      rw [stripLeadingUnits_wrapUnitChain _ _ _
            (Classical.choose_spec (Classical.choose_spec hex₁)).2.2,
          stripLeadingUnits_wrapUnitChain _ _ _
            (Classical.choose_spec (Classical.choose_spec hex₂)).2.2] at hstrip
      obtain ⟨hrule, hmap⟩ := ParseTree.node.inj hstrip
      have hrhs_eq : r₁.rhs = r₂.rhs := by simpa using congrArg ProdRule.rhs hrule
      have hr_eq : r₁ = r₂ := by
        cases r₁; cases r₂; simp only [ProdRule.mk.injEq] at *; exact ⟨hl₂.symm, hrhs_eq⟩
      subst hr_eq
      congr 1
      have hfor : ∀ {xs ys : List (ParseTree M T)} {syms : List (ESym M T)},
          ValidForest (elimUnitsCFG G) xs syms →
          ValidForest (elimUnitsCFG G) ys syms →
          (∀ x ∈ xs, ∀ y s, ValidTree (elimUnitsCFG G) x s →
            ValidTree (elimUnitsCFG G) y s →
            expandUnitTree G x = expandUnitTree G y → x = y) →
          xs.map (expandUnitTree G) = ys.map (expandUnitTree G) → xs = ys := by
        intro xs ys syms hfx hfy ih hm
        induction hfx generalizing ys with
        | nil => cases hfy; rfl
        | cons hx _ ih' =>
            cases hfy with
            | cons hy htl' =>
                simp only [List.map_cons, List.cons.injEq] at hm
                rw [ih _ (List.mem_cons_self ..) _ _ hx hy hm.1,
                  ih' htl' (fun z hz => ih z (List.mem_cons_of_mem _ hz)) hm.2]
      exact hfor hcs₁ hcs₂
        (fun x _ y s hx hy hxy => expandUnitTree_injective hx hy hxy) hmap

/-- `elimUnitsCFG G` preserves `SentenceUnambiguous`. -/
theorem elimUnitsCFG_sentenceUnambiguous {G : EarleyCFG M T} (hu : SentenceUnambiguous G) :
    SentenceUnambiguous (elimUnitsCFG G) := by
  intro u t₁ t₂ h₁ h₂ hy₁ hy₂
  have h1' := expandUnitTree_valid h₁
  have h2' := expandUnitTree_valid h₂
  have heq : expandUnitTree G t₁ = expandUnitTree G t₂ :=
    hu u _ _ h1' h2' ((expandUnitTree_yield G t₁).trans hy₁) ((expandUnitTree_yield G t₂).trans hy₂)
  exact expandUnitTree_injective h₁ h₂ heq

/-- `elimUnitsCFG G` recognizes the exact same language as `G`. -/
theorem earleyLang_elimUnitsCFG (G : EarleyCFG M T) :
    earleyLang (elimUnitsCFG G) = earleyLang G := by
  ext w
  simp only [mem_earleyLang_iff, elimUnitsCFG]
  constructor
  · rintro ⟨t, ht, hy⟩
    exact ⟨expandUnitTree G t, expandUnitTree_valid ht, (expandUnitTree_yield G t).trans hy⟩
  · rintro ⟨t, ht, hy⟩
    obtain ⟨u, hu, huy⟩ := elimUnitsCFG_tree_fwd ht
    exact ⟨u, hu, huy.trans hy⟩

/-- Unit-rule acyclicity for any productive `AllNTUnambiguous` grammar: no nonterminal admits a
nonempty unit cycle `A =>+_U A`. -/
theorem unitStep_acyclic_of_unamb {G : EarleyCFG M T} (hall : AllNTUnambiguous G)
    {A : M} (hprod : ∃ t : ParseTree M T, ValidTree G t (.nt A)) :
    ¬ Relation.TransGen (UnitStep G) A A := by
  intro hcyc
  have hsplit : ∀ {X Y : M}, Relation.TransGen (UnitStep G) X Y →
      ∃ B, UnitStep G X B ∧ UnitReach G B Y := by
    intro X Y h
    induction h with
    | single hxy => exact ⟨_, hxy, .refl⟩
    | tail _ hbc ih =>
        obtain ⟨B, hXB, hBr⟩ := ih
        exact ⟨B, hXB, Relation.ReflTransGen.tail hBr hbc⟩
  obtain ⟨B, hAB, hreach⟩ := hsplit hcyc
  obtain ⟨ps, hps⟩ := unitReach_exists_chain hreach
  obtain ⟨t, ht⟩ := hprod
  have ht' : ValidTree G (wrapUnitChain A (B :: ps) t) (.nt A) :=
    wrapUnitChain_valid (.cons hAB hps) ht
  have hy' : (wrapUnitChain A (B :: ps) t).yield = t.yield := wrapUnitChain_yield A (B :: ps) t
  have heq : wrapUnitChain A (B :: ps) t = t := hall A t.yield _ _ ht' ht hy' rfl
  have hsz_ge : ∀ (X : M) (qs : List M) (u : ParseTree M T),
      u.size ≤ (wrapUnitChain X qs u).size := by
    intro X qs u
    induction qs generalizing X with
    | nil => exact le_rfl
    | cons Y qs ih =>
        simp only [wrapUnitChain, ParseTree.size_node, forestSize_cons, forestSize_nil]
        have := ih Y; omega
  have hlt : t.size < (wrapUnitChain A (B :: ps) t).size := by
    simp only [wrapUnitChain, ParseTree.size_node, forestSize_cons, forestSize_nil]
    have := hsz_ge B ps t; omega
  rw [heq] at hlt
  exact Nat.lt_irrefl _ hlt

end ElimUnits

/-- **[MVS25-E1] Complete Unambiguous Fixed-Length `O(|G|^2)` CNF Normalization:**
Every `SentenceUnambiguous` `EarleyCFG G` accepting a nonempty fixed-length language of word length
`len >= 1` converts to an equivalent CNF `EarleyCFG G_cnf` over `BinNT N T` that preserves
`SentenceUnambiguous`, satisfies `mvsGrammarSize G_cnf <= 8 * (mvsGrammarSize G)^2`, and satisfies
`(lhsFinset G_cnf).card <= 2 * mvsGrammarSize G`. -/
theorem mvs25_ucfg_to_cnf_quad {N T : Type} (G : EarleyCFG N T) {len : ℕ}
    (hlen : ∀ w ∈ earleyLang G, w.length = len) (hpos_len : 1 ≤ len)
    (hne : (earleyLang G).Nonempty) (hu : SentenceUnambiguous G) :
    ∃ G_cnf : EarleyCFG (BinNT N T) T,
      IsCNF G_cnf ∧
      earleyLang G_cnf = earleyLang G ∧
      SentenceUnambiguous G_cnf ∧
      mvsGrammarSize G_cnf ≤ 8 * (mvsGrammarSize G) ^ 2 ∧
      (lhsFinset G_cnf).card ≤ 2 * mvsGrammarSize G := by
  let Ga := activeSubgrammar G
  let G1 := elimEpsCFG Ga
  let G2 := binarizeCFG G1
  let G3 := elimUnitsCFG G2
  have hGa_lang : earleyLang Ga = earleyLang G := earleyLang_activeSubgrammar G
  have hstart_pos : 0 < ntLen Ga Ga.start := by
    obtain ⟨w, hw⟩ := hne
    rw [← hGa_lang] at hw
    obtain ⟨t, ht, hy⟩ := mem_earleyLang_iff.mp hw
    have hocc : ∃ T0, ValidTree Ga T0 (.nt Ga.start) ∧ TreeHasNT T0 Ga.start := by
      obtain ⟨r, cs, rfl, hr, hlhs, hcs⟩ := validTree_nt_elim ht
      exact ⟨.node r cs, ht, Or.inl hlhs⟩
    have hlen_a : ∀ w ∈ earleyLang Ga, w.length = len := by rw [hGa_lang]; exact hlen
    have htlen := obs9_fixed_length_nt hlen_a hocc ht
    rw [hy] at htlen
    have hwl := hlen_a w hw
    omega
  have ⟨hbwd1, hall1⟩ := stripEps_tree_bwd_and_unamb hlen hne hu
  have hG1_lang : earleyLang G1 = earleyLang G := by
    rw [← hGa_lang]
    ext w
    simp only [mem_earleyLang_iff]
    constructor
    · rintro ⟨u, hu1, hy⟩
      obtain ⟨t, ht, hty⟩ := hbwd1 hu1
      exact ⟨t, ht, hty.trans hy⟩
    · rintro ⟨t, ht, hy⟩
      have hps : isPosSym Ga (.nt Ga.start) = true := by
        simp [isPosSym, hstart_pos]
      obtain ⟨u, hu1, huy⟩ := stripEps_tree_fwd hlen ht hps
      exact ⟨u, hu1, huy.trans hy⟩
  have hG1_pos : ∀ r ∈ G1.rules, 1 ≤ r.rhs.length := fun r hr => elimEpsCFG_rhs_pos hlen hr
  have hG1_unamb : SentenceUnambiguous G1 := fun u t₁ t₂ h₁ h₂ hy₁ hy₂ =>
    hall1 G1.start u t₁ t₂ h₁ h₂ hy₁ hy₂
  have ⟨hcol_sound, hcol_inj⟩ := collapseBinTree_spec G1
  have hG2_lang : earleyLang G2 = earleyLang G := by
    rw [← hG1_lang]
    ext w
    simp only [mem_earleyLang_iff]
    constructor
    · rintro ⟨t', ht', hy'⟩
      obtain ⟨hv, hy⟩ := hcol_sound ht'
      exact ⟨collapseBinTree G1.start t', hv, hy.trans hy'⟩
    · rintro ⟨t, ht, hy⟩
      obtain ⟨t', ht', hy'⟩ := binarizeCFG_tree_fwd hG1_pos ht
      exact ⟨t', ht', hy'.trans hy⟩
  have hG2_unamb : SentenceUnambiguous G2 := by
    intro u t₁ t₂ h₁ h₂ hy₁ hy₂
    obtain ⟨hv₁, hc₁⟩ := hcol_sound h₁
    obtain ⟨hv₂, hc₂⟩ := hcol_sound h₂
    have heq : collapseBinTree G1.start t₁ = collapseBinTree G1.start t₂ :=
      hG1_unamb u _ _ hv₁ hv₂ (hc₁.trans hy₁) (hc₂.trans hy₂)
    exact hcol_inj h₁ h₂ heq
  have hG3_cnf : IsCNF G3 := elimUnitsCFG_isCNF (fun r hr => binarizeCFG_rule_forms G1 hr)
  have hG3_lang : earleyLang G3 = earleyLang G := (earleyLang_elimUnitsCFG G2).trans hG2_lang
  have hG3_unamb : SentenceUnambiguous G3 := elimUnitsCFG_sentenceUnambiguous hG2_unamb
  have hG1_sz : mvsGrammarSize G1 ≤ mvsGrammarSize G :=
    Nat.le_trans (mvsGrammarSize_elimEpsCFG_le Ga) (mvsGrammarSize_activeSubgrammar_le G)
  have hG2_rules : G2.rules.length ≤ 2 * mvsGrammarSize G :=
    Nat.le_trans (binarizeCFG_rules_length_le G1) (Nat.mul_le_mul_left 2 hG1_sz)
  have hG3_rules : G3.rules.length ≤ 4 * (mvsGrammarSize G) ^ 2 := by
    calc G3.rules.length
        ≤ G2.rules.length * G2.rules.length := elimUnitsCFG_rules_length_le G2
      _ ≤ (2 * mvsGrammarSize G) * (2 * mvsGrammarSize G) :=
            Nat.mul_le_mul hG2_rules hG2_rules
      _ = 4 * (mvsGrammarSize G) ^ 2 := by ring
  have hG3_sz : mvsGrammarSize G3 ≤ 8 * (mvsGrammarSize G) ^ 2 := by
    have h2 : mvsGrammarSize G3 ≤ 2 * G3.rules.length := by
      unfold mvsGrammarSize
      have haux : ∀ rs : List (ProdRule (BinNT N T) T), (∀ r ∈ rs, r.rhs.length ≤ 2) →
          (rs.map fun r => r.rhs.length).sum ≤ 2 * rs.length := by
        intro rs hrs
        induction rs with
        | nil => simp
        | cons r tl ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            have h1 := hrs r (List.mem_cons_self ..)
            have h2' := ih (fun x hx => hrs x (List.mem_cons_of_mem r hx))
            omega
      exact haux G3.rules (fun r hr => (hG3_cnf.rhs_length_bounds hr).2)
    omega
  have hG3_lhs : (lhsFinset G3).card ≤ 2 * mvsGrammarSize G := by
    calc (lhsFinset G3).card
        ≤ (lhsFinset G2).card := Finset.card_le_card (lhsFinset_elimUnitsCFG_subset G2)
      _ ≤ G2.rules.length := lhsFinset_card_le_rules_length G2
      _ ≤ 2 * mvsGrammarSize G := hG2_rules
  exact ⟨G3, hG3_cnf, hG3_lang, hG3_unamb, hG3_sz, hG3_lhs⟩

end FixedLengthCNF

/-! ## Section 4: Word Rectangles, Observation 11, Heavy-Child Descent, and Proposition 7 -/

/-- A word rectangle (MVS25 Definition 5) of word length `N` with slice parameters `(n1, n2, n3)`. -/
def IsWordRectWith {T : Type} (N n₁ n₂ n₃ : ℕ) (R : Language T) : Prop :=
  n₁ + n₂ + n₃ = N ∧
  ∃ (L₁ L₂ : Language T),
    (∀ w ∈ L₁, w.length = n₁ + n₃) ∧
    (∀ w ∈ L₂, w.length = n₂) ∧
    ∀ w : List T, w ∈ R ↔
      w.length = N ∧ (w.take n₁ ++ w.drop (n₁ + n₂)) ∈ L₁ ∧ (w.drop n₁).take n₂ ∈ L₂

/-- A balanced word rectangle (MVS25 Definition 5): a word rectangle with `N / 3 <= n2 <= 2N / 3`,
written in exact integer form `N <= 3 * n2` and `3 * n2 <= 2 * N`. -/
def IsBalancedWordRect {T : Type} (N : ℕ) (R : Language T) : Prop :=
  ∃ n₁ n₂ n₃ : ℕ, IsWordRectWith N n₁ n₂ n₃ R ∧ N ≤ 3 * n₂ ∧ 3 * n₂ ≤ 2 * N

/-- **[MVS25-E1] Non-CNF 4-Child Counterexample (`NC14`):** A non-CNF rule `S -> A B C D` with
four length-1 children (`N = 4`) leaves every proper child at length `1`, violating the balanced
lower bound `4 <= 3 * 1`, illustrating why CNF normalization is essential before Proposition 7. -/
theorem non_cnf_four_child_counterexample :
    ∃ (N : ℕ) (children : List ℕ),
      N = 4 ∧ children = [1, 1, 1, 1] ∧ children.sum = N ∧
      ∀ c ∈ children, ¬ (N ≤ 3 * c) := by
  exact ⟨4, [1, 1, 1, 1], rfl, rfl, by decide, by decide⟩

mutual
/-- `TreeHasNTAt t off A i` holds when `t` (starting at yield offset `off`) has an internal node
with LHS `A` whose yield starts at offset `i`. -/
def TreeHasNTAt {N T : Type} : ParseTree N T → ℕ → N → ℕ → Prop
  | .leaf _, _, _, _ => False
  | .node r cs, off, A, i => (r.lhs = A ∧ off = i) ∨ ForestHasNTAt cs off A i

/-- `ForestHasNTAt cs off A i` holds when some tree in `cs` (laid out starting at `off`) contains
an internal node `(A, i)`. -/
def ForestHasNTAt {N T : Type} : List (ParseTree N T) → ℕ → N → ℕ → Prop
  | [], _, _, _ => False
  | c :: cs, off, A, i => TreeHasNTAt c off A i ∨ ForestHasNTAt cs (off + c.yield.length) A i
end

/-- `TreeAvoids S t off` holds when no internal node `(B, j)` of `t` (placed at `off`) lies in `S`. -/
def TreeAvoids {N T : Type} (S : Finset (N × ℕ)) (t : ParseTree N T) (off : ℕ) : Prop :=
  ∀ p ∈ S, ¬ TreeHasNTAt t off p.1 p.2

/-- Every pair `(A, i)` occurring in a valid tree of `G` has `A` in `lhsFinset G` and `i` within
the yield span `[off, off + t.yield.length]`. -/
theorem treeHasNTAt_bounds {N T : Type} {G : EarleyCFG N T} :
    ∀ {t : ParseTree N T} {sym : ESym N T} {off : ℕ} {A : N} {i : ℕ},
      ValidTree G t sym → TreeHasNTAt t off A i →
      A ∈ lhsFinset G ∧ off ≤ i ∧ i ≤ off + t.yield.length
  | .leaf _, _, _, _, _, .leaf _, h => False.elim h
  | .node r cs, _, off, A, i, .node hr hcs, h => by
      rcases h with ⟨rfl, rfl⟩ | hf
      · exact ⟨lhs_mem_lhsFinset_of_validTree (.node hr hcs), le_rfl, Nat.le_add_right ..⟩
      · have hfor : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)} {k : ℕ},
            ValidForest G xs syms →
            (∀ x ∈ xs, ∀ s k', ValidTree G x s → TreeHasNTAt x k' A i →
              A ∈ lhsFinset G ∧ k' ≤ i ∧ i ≤ k' + x.yield.length) →
            ForestHasNTAt xs k A i →
            A ∈ lhsFinset G ∧ k ≤ i ∧ i ≤ k + (forestYield xs).length := by
          intro xs syms k hfl ih hf'
          induction hfl generalizing k with
          | nil => cases hf'
          | cons hx _ ih' =>
              simp only [forestYield_cons, List.length_append]
              rcases hf' with h1 | h2
              · obtain ⟨hm, hlo, hhi⟩ := ih _ (List.mem_cons_self ..) _ k hx h1
                exact ⟨hm, hlo, by omega⟩
              · obtain ⟨hm, hlo, hhi⟩ := ih' (fun y hy => ih y (List.mem_cons_of_mem _ hy)) h2
                exact ⟨hm, by omega, by omega⟩
        simpa [ParseTree.yield_node] using
          hfor hcs (fun x _ s k' hx hh => treeHasNTAt_bounds hx hh) hf

/-- Extract the valid subtree rooted at `(A, i)` from a tree satisfying `TreeHasNTAt t off A i`,
preserving `TreeAvoids S` on the extracted subtree. -/
private theorem extract_subtree_at {N T : Type} {G : EarleyCFG N T} {S : Finset (N × ℕ)} :
    ∀ {t : ParseTree N T} {sym : ESym N T} {off : ℕ} {A : N} {i : ℕ},
      ValidTree G t sym → TreeHasNTAt t off A i → TreeAvoids S t off →
      ∃ u : ParseTree N T,
        ValidTree G u (.nt A) ∧
        TreeAvoids S u i ∧
        u.yield = (t.yield.drop (i - off)).take u.yield.length ∧
        (i - off) + u.yield.length ≤ t.yield.length
  | .leaf _, _, _, _, _, .leaf _, h, _ => False.elim h
  | .node r cs, _, off, A, i, .node hr hcs, hhas, hav => by
      rcases hhas with ⟨rfl, rfl⟩ | hf
      · exact ⟨.node r cs, .node hr hcs, hav, by simp, by simp⟩
      · have hav_for : ∀ p ∈ S, ¬ ForestHasNTAt cs off p.1 p.2 :=
          fun p hp hfp => hav p hp (Or.inr hfp)
        have hfor : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)} {k : ℕ},
            ValidForest G xs syms →
            (∀ x ∈ xs, ∀ s k', ValidTree G x s → TreeHasNTAt x k' A i → TreeAvoids S x k' →
              ∃ u, ValidTree G u (.nt A) ∧ TreeAvoids S u i ∧
                u.yield = (x.yield.drop (i - k')).take u.yield.length ∧
                (i - k') + u.yield.length ≤ x.yield.length) →
            ForestHasNTAt xs k A i →
            (∀ p ∈ S, ¬ ForestHasNTAt xs k p.1 p.2) →
            ∃ u, ValidTree G u (.nt A) ∧ TreeAvoids S u i ∧
              u.yield = ((forestYield xs).drop (i - k)).take u.yield.length ∧
              (i - k) + u.yield.length ≤ (forestYield xs).length := by
          intro xs syms k hfl ih hf' havf
          induction hfl generalizing k with
          | nil => cases hf'
          | @cons x s xs' syms' hx _ ih' =>
              simp only [forestYield_cons, List.length_append]
              rcases hf' with h1 | h2
              · have havx : TreeAvoids S x k := fun p hp hp1 => havf p hp (Or.inl hp1)
                obtain ⟨u, hu, havu, hyu, hle⟩ := ih x (List.mem_cons_self ..) s k hx h1 havx
                refine ⟨u, hu, havu, ?_, by omega⟩
                have htake : ((x.yield ++ forestYield xs').drop (i - k)).take u.yield.length =
                    (x.yield.drop (i - k)).take u.yield.length := by
                  rw [List.drop_append]
                  have hsub0 : i - k ≤ x.yield.length := by omega
                  rw [List.take_append_of_le_length (by rw [List.length_drop]; omega)]
                rw [htake]; exact hyu
              · have hge : k + x.yield.length ≤ i := by
                  have hfor_lo : ∀ {ys : List (ParseTree N T)} {ss' : List (ESym N T)} {m : ℕ},
                      ValidForest G ys ss' → ForestHasNTAt ys m A i → m ≤ i := by
                    intro ys ss' m hfy hfm
                    induction hfy generalizing m with
                    | nil => cases hfm
                    | cons hy _ ihy =>
                        rcases hfm with ha | hb
                        · exact (treeHasNTAt_bounds hy ha).2.1
                        · exact Nat.le_trans (Nat.le_add_right ..) (ihy hb)
                  exact hfor_lo ‹_› h2
                have havtl : ∀ p ∈ S, ¬ ForestHasNTAt xs' (k + x.yield.length) p.1 p.2 :=
                  fun p hp hp2 => havf p hp (Or.inr hp2)
                obtain ⟨u, hu, havu, hyu, hle⟩ :=
                  ih' (fun y hy => ih y (List.mem_cons_of_mem x hy)) h2 havtl
                refine ⟨u, hu, havu, ?_, by omega⟩
                have hdrop : (x.yield ++ forestYield xs').drop (i - k) =
                    (forestYield xs').drop (i - (k + x.yield.length)) := by
                  rw [List.drop_append, List.drop_of_length_le (by omega), List.nil_append]
                  congr 1; omega
                rw [hdrop]; exact hyu
        simpa [ParseTree.yield_node] using
          hfor hcs (fun x _ s k' hx hh havx => extract_subtree_at hx hh havx) hf hav_for

/-- Plug a same-length valid subtree `u` for `(A, i)` into `t` at `(A, i)`, preserving validity,
`TreeHasNTAt _ off A i`, and `TreeAvoids S` (proving **Observation 11** for live trees). -/
private theorem plug_same_len_subtree_at {N T : Type} {G : EarleyCFG N T} {S : Finset (N × ℕ)}
    {A : N} {i : ℕ} {u : ParseTree N T}
    (hu : ValidTree G u (.nt A)) (havu : TreeAvoids S u i)
    (hlen_eq : ∀ v : ParseTree N T, ValidTree G v (.nt A) → v.yield.length = u.yield.length) :
    ∀ {t : ParseTree N T} {sym : ESym N T} {off : ℕ},
      ValidTree G t sym → TreeHasNTAt t off A i → TreeAvoids S t off →
      ∃ t' : ParseTree N T,
        ValidTree G t' sym ∧
        t'.yield.length = t.yield.length ∧
        t'.yield = t.yield.take (i - off) ++ u.yield ++ t.yield.drop ((i - off) + u.yield.length) ∧
        TreeHasNTAt t' off A i ∧
        TreeAvoids S t' off
  | .leaf _, _, _, .leaf _, h, _ => False.elim h
  | .node r cs, _, off, .node hr hcs, hhas, hav => by
      rcases hhas with ⟨rfl, rfl⟩ | hf
      · have hlen := hlen_eq (.node r cs) (.node hr hcs)
        have hhasu : TreeHasNTAt u off r.lhs off := by
          obtain ⟨ru, csu, rfl, _, hlhsu, _⟩ := validTree_nt_elim hu
          exact Or.inl ⟨hlhsu, rfl⟩
        refine ⟨u, hu, hlen.symm, ?_, hhasu, havu⟩
        simp only [Nat.sub_self, List.take_zero, List.nil_append, Nat.zero_add,
          List.drop_of_length_le hlen.le, List.append_nil]
      · have hav_root : ∀ p ∈ S, ¬ (r.lhs = p.1 ∧ off = p.2) :=
          fun p hp hEq => hav p hp (Or.inl hEq)
        have hav_for : ∀ p ∈ S, ¬ ForestHasNTAt cs off p.1 p.2 :=
          fun p hp hfp => hav p hp (Or.inr hfp)
        have hfor : ∀ {xs : List (ParseTree N T)} {syms : List (ESym N T)} {k : ℕ},
            ValidForest G xs syms →
            (∀ x ∈ xs, ∀ s k', ValidTree G x s → TreeHasNTAt x k' A i → TreeAvoids S x k' →
              ∃ x', ValidTree G x' s ∧ x'.yield.length = x.yield.length ∧
                x'.yield = x.yield.take (i - k') ++ u.yield ++
                  x.yield.drop ((i - k') + u.yield.length) ∧
                TreeHasNTAt x' k' A i ∧ TreeAvoids S x' k') →
            ForestHasNTAt xs k A i →
            (∀ p ∈ S, ¬ ForestHasNTAt xs k p.1 p.2) →
            ∃ xs', ValidForest G xs' syms ∧
              (forestYield xs').length = (forestYield xs).length ∧
              forestYield xs' = (forestYield xs).take (i - k) ++ u.yield ++
                (forestYield xs).drop ((i - k) + u.yield.length) ∧
              ForestHasNTAt xs' k A i ∧
              (∀ p ∈ S, ¬ ForestHasNTAt xs' k p.1 p.2) := by
          intro xs syms k hfl ih hf' havf
          induction hfl generalizing k with
          | nil => cases hf'
          | @cons x s xs' syms' hx htl ih' =>
              rcases hf' with h1 | h2
              · have havx : TreeAvoids S x k := fun p hp hp1 => havf p hp (Or.inl hp1)
                obtain ⟨x', hx', hlenx, hyx, hhasx, havx'⟩ :=
                  ih x (List.mem_cons_self ..) s k hx h1 havx
                have hbounds := treeHasNTAt_bounds hx h1
                -- Also check `(i - k) + u.yield.length <= x.yield.length` via `extract_subtree_at`.
                obtain ⟨u₀, hu₀, _, _, hle₀⟩ := extract_subtree_at hx h1 havx
                have hu_len : u₀.yield.length = u.yield.length := hlen_eq u₀ hu₀
                have hle : (i - k) + u.yield.length ≤ x.yield.length := hu_len ▸ hle₀
                refine ⟨x' :: xs', .cons hx' htl, ?_, ?_, Or.inl hhasx, ?_⟩
                · simp [hlenx]
                · simp only [forestYield_cons]
                  rw [hyx, List.take_append_of_le_length (by omega),
                    List.drop_append_of_le_length (by omega)]
                  simp [List.append_assoc]
                · intro p hp hfp
                  rcases hfp with hp1 | hp2
                  · exact havx' p hp hp1
                  · rw [hlenx] at hp2
                    exact havf p hp (Or.inr hp2)
              · have hge : k + x.yield.length ≤ i := by
                  have hfor_lo : ∀ {ys : List (ParseTree N T)} {ss' : List (ESym N T)} {m : ℕ},
                      ValidForest G ys ss' → ForestHasNTAt ys m A i → m ≤ i := by
                    intro ys ss' m hfy hfm
                    induction hfy generalizing m with
                    | nil => cases hfm
                    | cons hy _ ihy =>
                        rcases hfm with ha | hb
                        · exact (treeHasNTAt_bounds hy ha).2.1
                        · exact Nat.le_trans (Nat.le_add_right ..) (ihy hb)
                  exact hfor_lo htl h2
                have havtl : ∀ p ∈ S, ¬ ForestHasNTAt xs' (k + x.yield.length) p.1 p.2 :=
                  fun p hp hp2 => havf p hp (Or.inr hp2)
                obtain ⟨xs'', hxs'', hlenxs, hyxs, hhasxs, havxs''⟩ :=
                  ih' (fun y hy => ih y (List.mem_cons_of_mem x hy)) h2 havtl
                refine ⟨x :: xs'', .cons hx hxs'', ?_, ?_, Or.inr hhasxs, ?_⟩
                · simp [hlenxs]
                · simp only [forestYield_cons]
                  rw [hyxs, List.take_append, List.drop_append]
                  have hsub1 : i - k - x.yield.length = i - (k + x.yield.length) := by omega
                  have hsub2 : i - k + u.yield.length - x.yield.length =
                      i - (k + x.yield.length) + u.yield.length := by omega
                  rw [List.take_of_length_le (l := x.yield) (by omega), hsub1,
                    List.drop_of_length_le (l := x.yield) (by omega), List.nil_append, hsub2]
                  simp [List.append_assoc]
                · intro p hp hfp
                  rcases hfp with hp1 | hp2
                  · exact havf p hp (Or.inl hp1)
                  · exact havxs'' p hp hp2
        obtain ⟨cs', hcs', hlen', hy', hhas', hav'⟩ :=
          hfor hcs (fun x _ s k' hx hh havx =>
            plug_same_len_subtree_at hu havu hlen_eq hx hh havx) hf hav_for
        refine ⟨.node r cs', .node hr hcs', hlen', hy', Or.inr hhas', ?_⟩
        intro p hp hp0
        rcases hp0 with hroot | hch
        · exact hav_root p hp hroot
        · exact hav' p hp hch

/-- **Observation 11 (Live-Tree Rectangle Lemma):** For a fixed-length active grammar `G` of word
length `N`, and any avoided pair set `S` and pair `(A, i)` with `i + ntLen G A <= N`, the set of
yields of valid start trees avoiding `S` that contain `(A, i)` is a word rectangle with parameters
`(i, ntLen G A, N - i - ntLen G A)`. -/
theorem obs11_live_trees_isWordRect {N T : Type} {G : EarleyCFG N T} {len : ℕ}
    (hlen : ∀ w ∈ earleyLang G, w.length = len)
    (hobs9 : ∀ A, ∀ u : ParseTree N T, ValidTree G u (.nt A) → u.yield.length = ntLen G A)
    (S : Finset (N × ℕ)) (A : N) (i : ℕ) (hbound : i + ntLen G A ≤ len) :
    IsWordRectWith len i (ntLen G A) (len - i - ntLen G A)
      { w : List T | ∃ t : ParseTree N T,
        ValidTree G t (.nt G.start) ∧ TreeAvoids S t 0 ∧ TreeHasNTAt t 0 A i ∧ t.yield = w } := by
  let R : Language T :=
    { w | ∃ t, ValidTree G t (.nt G.start) ∧ TreeAvoids S t 0 ∧ TreeHasNTAt t 0 A i ∧ t.yield = w }
  let L₁ : Language T :=
    { u | ∃ w ∈ R, u = w.take i ++ w.drop (i + ntLen G A) }
  let L₂ : Language T :=
    { v | ∃ w ∈ R, v = (w.drop i).take (ntLen G A) }
  refine ⟨by omega, L₁, L₂, ?_, ?_, ?_⟩
  · rintro u ⟨w, ⟨t, ht, _, _, rfl⟩, rfl⟩
    have hwl := hlen t.yield (mem_earleyLang_iff.mpr ⟨t, ht, rfl⟩)
    simp only [List.length_append, List.length_take, List.length_drop]
    omega
  · rintro v ⟨w, ⟨t, ht, _, _, rfl⟩, rfl⟩
    have hwl := hlen t.yield (mem_earleyLang_iff.mpr ⟨t, ht, rfl⟩)
    simp only [List.length_take, List.length_drop]
    omega
  · intro w
    constructor
    · intro hw
      obtain ⟨t, ht, hav, hhas, rfl⟩ := hw
      have hwl := hlen t.yield (mem_earleyLang_iff.mpr ⟨t, ht, rfl⟩)
      have hw' : t.yield ∈ R := ⟨t, ht, hav, hhas, rfl⟩
      exact ⟨hwl, ⟨t.yield, hw', rfl⟩, ⟨t.yield, hw', rfl⟩⟩
    · rintro ⟨hwl, ⟨w₁, ⟨t₁, ht₁, hav₁, hhas₁, rfl⟩, hL₁⟩, ⟨w₂, ⟨t₂, ht₂, hav₂, hhas₂, rfl⟩, hL₂⟩⟩
      obtain ⟨u₂, hu₂, havu₂, hyu₂, _⟩ := extract_subtree_at ht₂ hhas₂ hav₂
      have hu₂_len : u₂.yield.length = ntLen G A := hobs9 A u₂ hu₂
      have hlen_eq : ∀ v, ValidTree G v (.nt A) → v.yield.length = u₂.yield.length :=
        fun v hv => (hobs9 A v hv).trans hu₂_len.symm
      obtain ⟨t', ht', _, hy', hhas', hav'⟩ :=
        plug_same_len_subtree_at hu₂ havu₂ hlen_eq ht₁ hhas₁ hav₁
      refine ⟨t', ht', hav', hhas', ?_⟩
      rw [hy']
      simp only [Nat.sub_zero, hu₂_len] at hyu₂ ⊢
      have hwl₁ := hlen t₁.yield (mem_earleyLang_iff.mpr ⟨t₁, ht₁, rfl⟩)
      have htake_eq : t₁.yield.take i = w.take i := by
        have h1 := congrArg (List.take i) hL₁
        rw [List.take_append_of_le_length (by rw [List.length_take]; omega),
          List.take_append_of_le_length (by rw [List.length_take]; omega),
          List.take_take, List.take_take, Nat.min_self] at h1
        exact h1.symm
      have hdrop_eq : t₁.yield.drop (i + ntLen G A) = w.drop (i + ntLen G A) := by
        have h1 := congrArg (List.drop i) hL₁
        rw [List.drop_append_of_le_length (by rw [List.length_take]; omega),
          List.drop_append_of_le_length (by rw [List.length_take]; omega),
          List.drop_of_length_le (List.length_take_le i w),
          List.drop_of_length_le (List.length_take_le i t₁.yield),
          List.nil_append, List.nil_append] at h1
        exact h1.symm
      rw [htake_eq, hdrop_eq, hyu₂, ← hL₂]
      have hsplit : w.take i ++ (w.drop i).take (ntLen G A) ++ w.drop (i + ntLen G A) = w := by
        have h1 : w.take i ++ (w.drop i).take (ntLen G A) = w.take (i + ntLen G A) := by
          simpa [slice, Nat.add_sub_cancel_left] using take_append_slice w (Nat.le_add_right i (ntLen G A))
        rw [h1, List.take_append_drop]
      exact hsplit

/-- Heavy-child binary descent on a CNF parse tree: every valid CNF tree of yield length `len >= 2`
contains an internal node `(A, i)` whose subtree has balanced yield length
`len <= 3 * u.yield.length <= 2 * len`. -/
theorem cnf_tree_has_balanced_node {N T : Type} {G : EarleyCFG N T} (hcnf : IsCNF G)
    {len : ℕ} (hlen2 : 2 ≤ len) :
    ∀ {t : ParseTree N T} {A₀ : N} {off : ℕ},
      ValidTree G t (.nt A₀) →
      len ≤ 3 * t.yield.length →
      ∃ (A : N) (i : ℕ) (u : ParseTree N T),
        TreeHasNTAt t off A i ∧
        ValidTree G u (.nt A) ∧
        off ≤ i ∧ i + u.yield.length ≤ off + t.yield.length ∧
        len ≤ 3 * u.yield.length ∧ 3 * u.yield.length ≤ 2 * len := by
  have hmain : ∀ (sz : ℕ) (t : ParseTree N T) (A₀ : N) (off : ℕ), t.size ≤ sz →
      ValidTree G t (.nt A₀) → len ≤ 3 * t.yield.length →
      ∃ (A : N) (i : ℕ) (u : ParseTree N T),
        TreeHasNTAt t off A i ∧
        ValidTree G u (.nt A) ∧
        off ≤ i ∧ i + u.yield.length ≤ off + t.yield.length ∧
        len ≤ 3 * u.yield.length ∧ 3 * u.yield.length ≤ 2 * len := by
    intro sz
    induction sz using Nat.strong_induction_on with
    | h sz ih =>
        intro t A₀ off hsz ht hlo
        by_cases hhi : 3 * t.yield.length ≤ 2 * len
        · cases ht with
          | node hr hcs =>
              exact ⟨_, off, .node _ _, Or.inl ⟨rfl, rfl⟩, .node hr hcs, le_rfl, le_rfl, hlo, hhi⟩
        · -- `3 * t.yield.length > 2 * len >= 4`, so `t.yield.length >= 2`, forcing a binary CNF rule.
          cases ht with
          | @node r cs hr hcs =>
              rcases hcnf r hr with ⟨a, hrhs⟩ | ⟨B, C, hrhs⟩
              · rw [hrhs] at hcs
                cases hcs with
                | cons hc hnil =>
                    cases hnil; cases hc
                    simp at hhi
                    omega
              · rw [hrhs] at hcs
                cases hcs with
                | @cons c₁ _ _ _ hc₁ hrest =>
                    cases hrest with
                    | @cons c₂ _ _ _ hc₂ hnil =>
                        cases hnil
                        have hsum : (ParseTree.node r [c₁, c₂]).yield.length =
                            c₁.yield.length + c₂.yield.length := by
                          simp [List.length_append]
                        have hlt1 : c₁.size < sz := by
                          simp only [ParseTree.size_node, forestSize_cons, forestSize_nil] at hsz
                          omega
                        have hlt2 : c₂.size < sz := by
                          simp only [ParseTree.size_node, forestSize_cons, forestSize_nil] at hsz
                          omega
                        by_cases hcmp : c₂.yield.length ≤ c₁.yield.length
                        · have hlo1 : len ≤ 3 * c₁.yield.length := by omega
                          obtain ⟨A, i, u, hhas, hu, hle1, hle2, hbl, hbh⟩ :=
                            ih c₁.size hlt1 c₁ B off le_rfl hc₁ hlo1
                          exact ⟨A, i, u, Or.inr (Or.inl hhas), hu, hle1, by omega, hbl, hbh⟩
                        · have hlo2 : len ≤ 3 * c₂.yield.length := by omega
                          obtain ⟨A, i, u, hhas, hu, hle1, hle2, hbl, hbh⟩ :=
                            ih c₂.size hlt2 c₂ C (off + c₁.yield.length) le_rfl hc₂ hlo2
                          exact ⟨A, i, u, Or.inr (Or.inr (Or.inl hhas)), hu,
                            by omega, by omega, hbl, hbh⟩
  intro t A₀ off ht hlo
  exact hmain t.size t A₀ off le_rfl ht hlo

/-- **Proposition 7 (CNF Balanced Rectangle Cover):** Let `G` be a CNF grammar whose language
consists of words of length `len >= 2`. Then `earleyLang G` is a union of `ell <= len * (lhsFinset G).card`
(hence `ell <= len * mvsGrammarSize G`) balanced word rectangles. Moreover, if `G` is
`SentenceUnambiguous`, the rectangles are pairwise disjoint. -/
theorem mvs25_prop7_cnf_rectangle_cover {N T : Type} (G : EarleyCFG N T) (hcnf : IsCNF G)
    {len : ℕ} (hlen : ∀ w ∈ earleyLang G, w.length = len) (hlen2 : 2 ≤ len) :
    ∃ (Rs : List (Language T)),
      Rs.length ≤ len * (lhsFinset G).card ∧
      Rs.length ≤ len * mvsGrammarSize G ∧
      (∀ R ∈ Rs, IsBalancedWordRect len R) ∧
      (∀ w : List T, w ∈ earleyLang G ↔ ∃ R ∈ Rs, w ∈ R) ∧
      (SentenceUnambiguous G →
        ∀ i j : Fin Rs.length, i ≠ j → ∀ w : List T, ¬ (w ∈ Rs[i] ∧ w ∈ Rs[j])) := by
  let Ga := activeSubgrammar G
  have hGa_cnf : IsCNF Ga := activeSubgrammar_isCNF hcnf
  have hGa_lang : earleyLang Ga = earleyLang G := earleyLang_activeSubgrammar G
  have hGa_len : ∀ w ∈ earleyLang Ga, w.length = len := by rw [hGa_lang]; exact hlen
  have hobs9 : ∀ A, ∀ u : ParseTree N T, ValidTree Ga u (.nt A) → u.yield.length = ntLen Ga A := by
    intro A u hu
    have hocc : ∃ T0, ValidTree Ga T0 (.nt Ga.start) ∧ TreeHasNT T0 A := by
      cases hu with
      | node hr _ => exact activeSubgrammar_lhs_occurs hr
    exact obs9_fixed_length_nt hGa_len hocc hu
  let pool : Finset (N × ℕ) := (lhsFinset Ga) ×ˢ Finset.range len
  -- Strong induction on the number of remaining pairs `(pool \ S).card`.
  have hiter : ∀ (rem : ℕ) (S : Finset (N × ℕ)), (pool \ S).card ≤ rem →
      ∃ Rs : List (Language T),
        Rs.length ≤ rem ∧
        (∀ R ∈ Rs, IsBalancedWordRect len R) ∧
        (∀ w : List T,
          (∃ t : ParseTree N T, ValidTree Ga t (.nt Ga.start) ∧ TreeAvoids S t 0 ∧ t.yield = w) ↔
            ∃ R ∈ Rs, w ∈ R) ∧
        (SentenceUnambiguous Ga →
          ∀ i j : Fin Rs.length, i ≠ j → ∀ w : List T, ¬ (w ∈ Rs[i] ∧ w ∈ Rs[j])) := by
    intro rem
    induction rem with
    | zero =>
        intro S hrem
        refine ⟨[], le_rfl, (fun _ h => by cases h), ?_, fun _ i => Fin.elim0 i⟩
        intro w
        simp only [List.not_mem_nil, false_and, exists_false, iff_false]
        rintro ⟨t, ht, hav, rfl⟩
        have hwl : t.yield.length = len := hGa_len t.yield (mem_earleyLang_iff.mpr ⟨t, ht, rfl⟩)
        obtain ⟨A, i, u, hhas, hu, _, hhi, hbl, _⟩ :=
          cnf_tree_has_balanced_node hGa_cnf hlen2 (off := 0) ht (by omega)
        have hA_mem : A ∈ lhsFinset Ga := lhs_mem_lhsFinset_of_validTree hu
        have hu_pos : 1 ≤ u.yield.length := by omega
        have hi_lt : i < len := by omega
        have hp_mem : (A, i) ∈ pool := Finset.mem_product.mpr ⟨hA_mem, Finset.mem_range.mpr hi_lt⟩
        have hp_not_S : (A, i) ∉ S := fun hS => hav (A, i) hS hhas
        have hpos_card : 0 < (pool \ S).card :=
          Finset.card_pos.mpr ⟨(A, i), Finset.mem_sdiff.mpr ⟨hp_mem, hp_not_S⟩⟩
        omega
    | succ rem ih =>
        intro S hrem
        by_cases hlive : ∃ t : ParseTree N T, ValidTree Ga t (.nt Ga.start) ∧ TreeAvoids S t 0
        · obtain ⟨t₀, ht₀, hav₀⟩ := hlive
          have hwl₀ : t₀.yield.length = len :=
            hGa_len t₀.yield (mem_earleyLang_iff.mpr ⟨t₀, ht₀, rfl⟩)
          obtain ⟨A, i, u, hhas, hu, _, hhi, hbl, hbh⟩ :=
            cnf_tree_has_balanced_node hGa_cnf hlen2 (off := 0) ht₀ (by omega)
          have hu_len : u.yield.length = ntLen Ga A := hobs9 A u hu
          have hA_mem : A ∈ lhsFinset Ga := lhs_mem_lhsFinset_of_validTree hu
          have hi_lt : i < len := by omega
          have hp_mem : (A, i) ∈ pool := Finset.mem_product.mpr ⟨hA_mem, Finset.mem_range.mpr hi_lt⟩
          have hp_not_S : (A, i) ∉ S := fun hS => hav₀ (A, i) hS hhas
          let R₀ : Language T :=
            { w | ∃ t, ValidTree Ga t (.nt Ga.start) ∧ TreeAvoids S t 0 ∧
              TreeHasNTAt t 0 A i ∧ t.yield = w }
          have hR₀_bal : IsBalancedWordRect len R₀ :=
            ⟨i, ntLen Ga A, len - i - ntLen Ga A,
              obs11_live_trees_isWordRect hGa_len hobs9 S A i (by omega),
              by omega, by omega⟩
          let S' := insert (A, i) S
          have hsdiff : pool \ S' = (pool \ S).erase (A, i) := by
            ext p
            simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
            tauto
          have hrem' : (pool \ S').card ≤ rem := by
            rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨hp_mem, hp_not_S⟩)]
            omega
          obtain ⟨Rs', hlen', hbal', hcov', hdisj'⟩ := ih S' hrem'
          refine ⟨R₀ :: Rs', by simp; omega, ?_, ?_, ?_⟩
          · intro R hR
            rcases List.mem_cons.mp hR with rfl | hR'
            · exact hR₀_bal
            · exact hbal' R hR'
          · intro w
            constructor
            · rintro ⟨t, ht, hav, rfl⟩
              by_cases hhit : TreeHasNTAt t 0 A i
              · exact ⟨R₀, List.mem_cons_self .., ⟨t, ht, hav, hhit, rfl⟩⟩
              · have hav' : TreeAvoids S' t 0 := by
                  intro p hp
                  rcases Finset.mem_insert.mp hp with rfl | hpS
                  · exact hhit
                  · exact hav p hpS
                obtain ⟨R, hR, hwR⟩ := (hcov' t.yield).mp ⟨t, ht, hav', rfl⟩
                exact ⟨R, List.mem_cons_of_mem R₀ hR, hwR⟩
            · rintro ⟨R, hR, hwR⟩
              rcases List.mem_cons.mp hR with rfl | hR'
              · obtain ⟨t, ht, hav, _, rfl⟩ := hwR
                exact ⟨t, ht, hav, rfl⟩
              · obtain ⟨t, ht, hav', rfl⟩ := (hcov' w).mpr ⟨R, hR', hwR⟩
                exact ⟨t, ht, fun p hp => hav' p (Finset.mem_insert_of_mem hp), rfl⟩
          · intro hua i₁ i₂ hne w ⟨hw₁, hw₂⟩
            rcases Fin.eq_zero_or_eq_succ i₁ with rfl | ⟨j₁, rfl⟩ <;>
            rcases Fin.eq_zero_or_eq_succ i₂ with rfl | ⟨j₂, rfl⟩
            · exact hne rfl
            · obtain ⟨t₁, ht₁, _, hhit₁, hy₁⟩ := hw₁
              obtain ⟨t₂, ht₂, hav₂', hy₂⟩ := (hcov' w).mpr ⟨Rs'[j₂], List.getElem_mem .., hw₂⟩
              have hteq : t₁ = t₂ := hua w t₁ t₂ ht₁ ht₂ hy₁ hy₂
              rw [hteq] at hhit₁
              exact hav₂' (A, i) (Finset.mem_insert_self ..) hhit₁
            · obtain ⟨t₂, ht₂, _, hhit₂, hy₂⟩ := hw₂
              obtain ⟨t₁, ht₁, hav₁', hy₁⟩ := (hcov' w).mpr ⟨Rs'[j₁], List.getElem_mem .., hw₁⟩
              have hteq : t₁ = t₂ := hua w t₁ t₂ ht₁ ht₂ hy₁ hy₂
              rw [← hteq] at hhit₂
              exact hav₁' (A, i) (Finset.mem_insert_self ..) hhit₂
            · exact hdisj' hua j₁ j₂ (fun h => hne (congrArg Fin.succ h)) w ⟨hw₁, hw₂⟩
        · refine ⟨[], Nat.zero_le _, (fun _ h => by cases h), ?_, fun _ i => Fin.elim0 i⟩
          intro w
          simp only [List.not_mem_nil, false_and, exists_false, iff_false]
          rintro ⟨t, ht, hav, _⟩
          exact hlive ⟨t, ht, hav⟩
  obtain ⟨Rs, hlen_rs, hbal_rs, hcov_rs, hdisj_rs⟩ := hiter pool.card ∅ (by simp)
  have hpool_card : pool.card ≤ len * (lhsFinset G).card := by
    simp only [pool, Finset.card_product, Finset.card_range]
    have hsub : (lhsFinset Ga).card ≤ (lhsFinset G).card :=
      Finset.card_le_card (lhsFinset_activeSubgrammar_subset G)
    calc (lhsFinset Ga).card * len ≤ (lhsFinset G).card * len := Nat.mul_le_mul_right len hsub
      _ = len * (lhsFinset G).card := Nat.mul_comm ..
  have hcard_sz : (lhsFinset G).card ≤ mvsGrammarSize G :=
    Nat.le_trans (lhsFinset_card_le_rules_length G) hcnf.rules_length_le_size
  refine ⟨Rs, Nat.le_trans hlen_rs hpool_card,
    Nat.le_trans hlen_rs (Nat.le_trans hpool_card (Nat.mul_le_mul_left len hcard_sz)),
    hbal_rs, ?_, ?_⟩
  · intro w
    rw [← hGa_lang, mem_earleyLang_iff, ← hcov_rs w]
    exact ⟨fun ⟨t, ht, hy⟩ => ⟨t, ht, (fun _ h => by cases h), hy⟩,
      fun ⟨t, ht, _, hy⟩ => ⟨t, ht, hy⟩⟩
  · intro hu
    exact hdisj_rs (sentenceUnambiguous_activeSubgrammar hu)

/-- **[MVS25-E1] General uCFG Proposition 7 (Arbitrary Unambiguous CFG -> Disjoint Balanced
Rectangle Cover):** Composing `mvs25_ucfg_to_cnf_quad` with `mvs25_prop7_cnf_rectangle_cover`
yields BOTH the paper's CNF path (`ell <= len * mvsGrammarSize G_cnf <= 8 * len * |G|^2`) AND the
sharp nonterminal-count bound (`ell <= 2 * len * |G|`). -/
theorem mvs25_prop7_general_ucfg_rectangle_cover {N T : Type} (G : EarleyCFG N T)
    {len : ℕ} (hlen : ∀ w ∈ earleyLang G, w.length = len) (hlen2 : 2 ≤ len)
    (hne : (earleyLang G).Nonempty) (hu : SentenceUnambiguous G) :
    ∃ (G_cnf : EarleyCFG (BinNT N T) T) (Rs : List (Language T)),
      IsCNF G_cnf ∧
      earleyLang G_cnf = earleyLang G ∧
      SentenceUnambiguous G_cnf ∧
      mvsGrammarSize G_cnf ≤ 8 * (mvsGrammarSize G) ^ 2 ∧
      Rs.length ≤ len * mvsGrammarSize G_cnf ∧
      Rs.length ≤ 2 * len * mvsGrammarSize G ∧
      (∀ R ∈ Rs, IsBalancedWordRect len R) ∧
      (∀ w : List T, w ∈ earleyLang G ↔ ∃ R ∈ Rs, w ∈ R) ∧
      (∀ i j : Fin Rs.length, i ≠ j → ∀ w : List T, ¬ (w ∈ Rs[i] ∧ w ∈ Rs[j])) := by
  obtain ⟨G_cnf, hcnf, hlang, hun, hsz, hlhs⟩ :=
    mvs25_ucfg_to_cnf_quad G hlen (by omega) hne hu
  have hlen_cnf : ∀ w ∈ earleyLang G_cnf, w.length = len := by rw [hlang]; exact hlen
  obtain ⟨Rs, hrlhs, hrsz, hbal, hcov, hdisj⟩ :=
    mvs25_prop7_cnf_rectangle_cover G_cnf hcnf hlen_cnf hlen2
  refine ⟨G_cnf, Rs, hcnf, hlang, hun, hsz, hrsz, ?_, hbal, ?_, hdisj hun⟩
  · calc Rs.length ≤ len * (lhsFinset G_cnf).card := hrlhs
      _ ≤ len * (2 * mvsGrammarSize G) := Nat.mul_le_mul_left len hlhs
      _ = 2 * len * mvsGrammarSize G := by ring
  · intro w; rw [← hlang]; exact hcov w

end PNP.MVS25UCFGModelAndParseSplitCore
