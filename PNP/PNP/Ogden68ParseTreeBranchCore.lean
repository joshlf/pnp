/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic

/-!
# Parse Trees, Branch Points, and Subtree Surgery for Ogden's Lemma

This module builds the foundational grammar, parse-tree, subtree-surgery, and branch-point
counting machinery for William Ogden, *A helpful result for proving inherent ambiguity*,
Mathematical Systems Theory 2(3):191–194 (1968), `doi:10.1007/bf01694004`.

## Main Definitions and Results

1. **Context-free grammars and Chomsky Normal Form (`OgdenCFG`, `OgdenCNF`):**
   Finite-rule context-free grammars over arbitrary finite nonterminal types `N` and terminal
   alphabets `T`, together with Chomsky Normal Form (`IsCNF`, `OgdenCNF`) and maximum RHS
   branching bound `branchBound G := max 2 G.maxRhsLen`.
2. **Parse trees and ambiguity (`RawTree`, `ParseTree`, `IsUnambiguous`, `IsInherentlyAmbiguous`):**
   Ordered labeled derivation trees with exact terminal `yield`, structural validity `RawTree.Valid`,
   unambiguity (at most one valid parse tree per word), and inherent ambiguity of context-free
   languages.
3. **One-hole tree contexts and pumping (`RawCtx`, `pumpTree`, `rawTree_no_crossing_subtrees`):**
   Context plugging, composition, and `i`-fold iteration yielding `u ++ v^i ++ w ++ x^i ++ y` with
   preservation of grammar validity, plus the non-crossing subtree trichotomy needed to distinguish
   parse trees in the inherent ambiguity theorem.
4. **Distinguished leaf positions and Ogden's branch-point spine lemma (`markedCount`,
   `isBranchPoint`, `greedyBranchCount`, `ogden68_branch_path_bound`, `extractBranchSpine`):**
   For any marked tree with maximum branching `≤ b` (`b ≥ 2`), following a maximum-marked child at
   every internal node yields `markedCount t ≤ b ^ greedyBranchCount t`, so `b ^ k ≤ markedCount t`
   forces at least `k` branch points along the greedy spine and decomposes the tree into explicit
   branch-point contexts with bounded suffix mark counts.

## Prior-Art Note

General context-free grammar formalizations exist in prior libraries (including `cslib-frontier`'s
`ContextFreeGrammar.lean` and the Isabelle AFP `Context_Free_Grammar` entry). This module provides
a self-contained representation tailored to distinguished-position branch-point spines and
parse-tree identity proofs for inherent ambiguity.
-/

namespace PNP.Ogden68

/-! ## Section 1: Context-Free Grammars and Chomsky Normal Form -/

/-- A grammar symbol is either a nonterminal in `N` or a terminal in `T`. -/
inductive Sym (N T : Type) where
  | nt : N → Sym N T
  | tm : T → Sym N T
deriving DecidableEq, Repr

/-- A context-free grammar with start symbol `start` and finite production list `rules`. -/
structure OgdenCFG (N T : Type) where
  -- Start nonterminal of the grammar.
  start : N
  -- Finite list of production rules `(A, rhs)` representing `A → rhs`.
  rules : List (N × List (Sym N T))

/-- Maximum length of a right-hand side appearing in `G.rules`. -/
def OgdenCFG.maxRhsLen {N T : Type} (G : OgdenCFG N T) : ℕ :=
  G.rules.foldr (fun r acc => max r.2.length acc) 0

/-- Every rule in `G.rules` has right-hand-side length at most `G.maxRhsLen`. -/
theorem OgdenCFG.rhs_len_le_maxRhsLen {N T : Type} (G : OgdenCFG N T)
    {A : N} {rhs : List (Sym N T)} (h : (A, rhs) ∈ G.rules) :
    rhs.length ≤ G.maxRhsLen := by
  unfold OgdenCFG.maxRhsLen
  have haux : ∀ rs : List (N × List (Sym N T)), (A, rhs) ∈ rs →
      rhs.length ≤ rs.foldr (fun r acc => max r.2.length acc) 0 := by
    intro rs hrs
    induction rs with
    | nil => cases hrs
    | cons hd tl ih =>
        simp only [List.foldr_cons]
        rcases List.mem_cons.mp hrs with rfl | htl
        · exact le_max_left _ _
        · exact le_trans (ih htl) (le_max_right _ _)
  exact haux G.rules h

/-- Branching bound `max 2 G.maxRhsLen`, ensuring the exponential base is always at least `2`. -/
def OgdenCFG.branchBound {N T : Type} (G : OgdenCFG N T) : ℕ :=
  max 2 G.maxRhsLen

/-- The branching bound of any grammar is at least `2`. -/
theorem OgdenCFG.two_le_branchBound {N T : Type} (G : OgdenCFG N T) :
    2 ≤ G.branchBound :=
  le_max_left 2 _

/-- Every production rule has right-hand-side length at most `G.branchBound`. -/
theorem OgdenCFG.rhs_len_le_branchBound {N T : Type} (G : OgdenCFG N T)
    {A : N} {rhs : List (Sym N T)} (h : (A, rhs) ∈ G.rules) :
    rhs.length ≤ G.branchBound :=
  le_trans (G.rhs_len_le_maxRhsLen h) (le_max_right 2 _)

/-- Predicate asserting that a single production rule is in Chomsky Normal Form (`A → BC` or
`A → a`). -/
def IsCNFRule {N T : Type} (r : N × List (Sym N T)) : Prop :=
  (∃ B C : N, r.2 = [.nt B, .nt C]) ∨ (∃ a : T, r.2 = [.tm a])

/-- Predicate asserting that every rule of `G` is in Chomsky Normal Form. -/
def OgdenCFG.IsCNF {N T : Type} (G : OgdenCFG N T) : Prop :=
  ∀ r ∈ G.rules, IsCNFRule r

/-- Any rule in a CNF grammar has right-hand-side length at most `2`. -/
theorem OgdenCFG.maxRhsLen_le_two_of_isCNF {N T : Type} (G : OgdenCFG N T) (hcnf : G.IsCNF) :
    G.maxRhsLen ≤ 2 := by
  unfold OgdenCFG.maxRhsLen
  have haux : ∀ rs : List (N × List (Sym N T)), (∀ r ∈ rs, IsCNFRule r) →
      rs.foldr (fun r acc => max r.2.length acc) 0 ≤ 2 := by
    intro rs hrs
    induction rs with
    | nil => simp
    | cons hd tl ih =>
        simp only [List.foldr_cons, Nat.max_le]
        constructor
        · rcases hrs hd List.mem_cons_self with ⟨B, C, h⟩ | ⟨a, h⟩ <;> simp [h]
        · exact ih (fun r hr => hrs r (List.mem_cons_of_mem _ hr))
  exact haux G.rules hcnf

/-- Every CNF grammar has `branchBound G = 2`. -/
theorem OgdenCFG.branchBound_eq_two_of_isCNF {N T : Type} (G : OgdenCFG N T) (hcnf : G.IsCNF) :
    G.branchBound = 2 := by
  have h1 := G.two_le_branchBound
  have h2 : G.branchBound ≤ 2 := max_le (le_refl 2) (G.maxRhsLen_le_two_of_isCNF hcnf)
  omega

/-- Explicit Chomsky Normal Form grammar separating binary rules `A → BC` and terminal rules
`A → a`. -/
structure OgdenCNF (N T : Type) where
  -- Start nonterminal.
  start : N
  -- Binary productions `(A, B, C)` representing `A → B C`.
  binRules : List (N × N × N)
  -- Terminal productions `(A, a)` representing `A → a`.
  termRules : List (N × T)

/-- Converts an `OgdenCNF` into a general `OgdenCFG`. -/
def OgdenCNF.toCFG {N T : Type} (G : OgdenCNF N T) : OgdenCFG N T where
  start := G.start
  rules := G.binRules.map (fun r => (r.1, [.nt r.2.1, .nt r.2.2])) ++
           G.termRules.map (fun r => (r.1, [.tm r.2]))

/-- The `OgdenCFG` produced by `OgdenCNF.toCFG` satisfies `IsCNF`. -/
theorem OgdenCNF.toCFG_isCNF {N T : Type} (G : OgdenCNF N T) : G.toCFG.IsCNF := by
  intro r hr
  simp only [OgdenCNF.toCFG, List.mem_append, List.mem_map] at hr
  rcases hr with ⟨⟨A, B, C⟩, _, rfl⟩ | ⟨⟨A, a⟩, _, rfl⟩
  · exact Or.inl ⟨B, C, rfl⟩
  · exact Or.inr ⟨a, rfl⟩

/-! ## Section 2: Raw Parse Trees, Validity, Yield, and Ambiguity -/

/-- An unindexed ordered derivation tree with terminal leaves and nonterminal internal nodes. -/
inductive RawTree (N T : Type) where
  | leaf (a : T) : RawTree N T
  | node (A : N) (children : List (RawTree N T)) : RawTree N T
deriving Repr

/-- Size helper: any element of `cs` has strictly smaller `sizeOf` than `RawTree.node A cs`. -/
theorem sizeOf_lt_node {N T : Type} [SizeOf N] [SizeOf T] {A : N} {cs : List (RawTree N T)}
    {c : RawTree N T} (hc : c ∈ cs) : sizeOf c < sizeOf (RawTree.node A cs) := by
  have h1 : sizeOf c < sizeOf cs := List.sizeOf_lt_of_mem hc
  have h2 : sizeOf cs < sizeOf (RawTree.node A cs) := by
    simp [RawTree.node.sizeOf_spec]
    omega
  omega

/-- Clean structural induction principle for the nested inductive type `RawTree`. -/
theorem RawTree.ind {N T : Type} {P : RawTree N T → Prop}
    (hleaf : ∀ a, P (.leaf a))
    (hnode : ∀ A cs, (∀ c ∈ cs, P c) → P (.node A cs)) :
    ∀ t, P t := by
  have h : ∀ n (t : RawTree N T), sizeOf t ≤ n → P t := by
    intro n
    induction n with
    | zero =>
        intro t ht
        cases t with
        | leaf a => exact hleaf a
        | node A cs => simp [RawTree.node.sizeOf_spec] at ht
    | succ k ih =>
        intro t ht
        cases t with
        | leaf a => exact hleaf a
        | node A cs =>
            apply hnode A cs
            intro c hc
            have hlt := sizeOf_lt_node (A := A) hc
            exact ih c (by omega)
  intro t
  exact h (sizeOf t) t (le_refl _)

/-- Root grammar symbol of a `RawTree`. -/
def RawTree.rootSym {N T : Type} : RawTree N T → Sym N T
  | .leaf a => .tm a
  | .node A _ => .nt A

/-- Terminal yield (frontier word) of a `RawTree`, reading leaves left to right. -/
def RawTree.yield {N T : Type} : RawTree N T → List T
  | .leaf a => [a]
  | .node _ cs => (cs.map RawTree.yield).flatten

/-- Total number of terminal leaves in a `RawTree`. -/
def RawTree.leafCount {N T : Type} : RawTree N T → ℕ
  | .leaf _ => 1
  | .node _ cs => (cs.map RawTree.leafCount).sum

/-- The leaf count of a `RawTree` equals the length of its terminal yield. -/
theorem RawTree.leafCount_eq_yield_length {N T : Type} (t : RawTree N T) :
    t.leafCount = t.yield.length := by
  refine RawTree.ind (P := fun t => t.leafCount = t.yield.length) ?_ ?_ t
  · intro a
    simp [RawTree.leafCount, RawTree.yield]
  · intro A cs ih
    simp only [RawTree.leafCount, RawTree.yield, List.length_flatten]
    congr 1
    have haux : ∀ l : List (RawTree N T),
        (∀ c ∈ l, c.leafCount = c.yield.length) →
        l.map RawTree.leafCount = (l.map RawTree.yield).map List.length := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ihr =>
          simp only [List.map_cons]
          rw [hl x List.mem_cons_self, ihr (fun c hc => hl c (List.mem_cons_of_mem _ hc))]
    exact haux cs ih

/-- Maps a function over all terminal leaf labels of a `RawTree`, preserving tree shape. -/
def RawTree.mapTerm {N T₁ T₂ : Type} (f : T₁ → T₂) : RawTree N T₁ → RawTree N T₂
  | .leaf a => .leaf (f a)
  | .node A cs => .node A (cs.map (RawTree.mapTerm f))

/-- Mapping terminals commutes with taking the terminal yield. -/
theorem RawTree.mapTerm_yield {N T₁ T₂ : Type} (f : T₁ → T₂) (t : RawTree N T₁) :
    (t.mapTerm f).yield = t.yield.map f := by
  refine RawTree.ind (P := fun t => (t.mapTerm f).yield = t.yield.map f) ?_ ?_ t
  · intro a
    simp [RawTree.mapTerm, RawTree.yield]
  · intro A cs ih
    simp only [RawTree.mapTerm, RawTree.yield, List.map_flatten, List.map_map]
    congr 1
    have haux : ∀ l : List (RawTree N T₁),
        (∀ c ∈ l, (c.mapTerm f).yield = c.yield.map f) →
        l.map (RawTree.yield ∘ RawTree.mapTerm f) = l.map (List.map f ∘ RawTree.yield) := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ihr =>
          simp only [List.map_cons, Function.comp_apply]
          rw [hl x List.mem_cons_self, ihr (fun c hc => hl c (List.mem_cons_of_mem _ hc))]
    exact haux cs ih

/-- Maximum number of children of any internal node in a `RawTree`. -/
def RawTree.maxBranching {N T : Type} : RawTree N T → ℕ
  | .leaf _ => 0
  | .node _ cs => max cs.length ((cs.map RawTree.maxBranching).foldr max 0)

/-- Helper: `foldr max 0 l ≤ b` iff every element of `l` is at most `b`. -/
theorem foldr_max_le_iff (l : List ℕ) (b : ℕ) :
    l.foldr max 0 ≤ b ↔ ∀ x ∈ l, x ≤ b := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldr_cons, Nat.max_le, ih, List.mem_cons, forall_eq_or_imp]

/-- Mapping terminals preserves `maxBranching`. -/
theorem RawTree.mapTerm_maxBranching {N T₁ T₂ : Type} (f : T₁ → T₂) (t : RawTree N T₁) :
    (t.mapTerm f).maxBranching = t.maxBranching := by
  refine RawTree.ind (P := fun t => (t.mapTerm f).maxBranching = t.maxBranching) ?_ ?_ t
  · intro a
    simp [RawTree.mapTerm, RawTree.maxBranching]
  · intro A cs ih
    simp only [RawTree.mapTerm, RawTree.maxBranching, List.length_map, List.map_map]
    congr 2
    have haux : ∀ l : List (RawTree N T₁),
        (∀ c ∈ l, (c.mapTerm f).maxBranching = c.maxBranching) →
        l.map (RawTree.maxBranching ∘ RawTree.mapTerm f) = l.map RawTree.maxBranching := by
      intro l hl
      induction l with
      | nil => rfl
      | cons x xs ihr =>
          simp only [List.map_cons, Function.comp_apply]
          rw [hl x List.mem_cons_self, ihr (fun c hc => hl c (List.mem_cons_of_mem _ hc))]
    exact haux cs ih

/-- Structural validity of a `RawTree` with respect to an `OgdenCFG`: every internal node uses a
production in `G.rules` matching its children's root symbols. -/
def RawTree.Valid {N T : Type} (G : OgdenCFG N T) : RawTree N T → Prop
  | .leaf _ => True
  | .node A cs => (A, cs.map RawTree.rootSym) ∈ G.rules ∧ ∀ c ∈ cs, c.Valid G

/-- Every `Valid` parse tree of `G` has `maxBranching ≤ G.branchBound`. -/
theorem RawTree.maxBranching_le_branchBound {N T : Type} {G : OgdenCFG N T}
    {t : RawTree N T} (hv : t.Valid G) : t.maxBranching ≤ G.branchBound := by
  refine RawTree.ind (P := fun t => t.Valid G → t.maxBranching ≤ G.branchBound) ?_ ?_ t hv
  · intro a _
    simp [RawTree.maxBranching]
  · intro A cs ih hnode
    simp only [RawTree.Valid] at hnode
    rcases hnode with ⟨hrule, hcs⟩
    simp only [RawTree.maxBranching, Nat.max_le]
    constructor
    · have hlen := G.rhs_len_le_branchBound hrule
      simpa [List.length_map] using hlen
    · rw [foldr_max_le_iff]
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      exact ih c hc (hcs c hc)

/-- A complete valid parse tree of `G` rooted at `G.start`. -/
structure ParseTree {N T : Type} (G : OgdenCFG N T) where
  -- Underlying ordered tree.
  tree : RawTree N T
  -- Root symbol matches `G.start`.
  root_eq : tree.rootSym = .nt G.start
  -- Every internal node obeys a rule of `G`.
  valid : tree.Valid G

/-- Extensionality for `ParseTree`: two parse trees are equal iff their underlying `RawTree`s are. -/
@[ext] theorem ParseTree.ext {N T : Type} {G : OgdenCFG N T} {t₁ t₂ : ParseTree G}
    (h : t₁.tree = t₂.tree) : t₁ = t₂ := by
  cases t₁
  cases t₂
  cases h
  rfl

/-- Yield of a complete `ParseTree`. -/
def ParseTree.yield {N T : Type} {G : OgdenCFG N T} (t : ParseTree G) : List T :=
  t.tree.yield

/-- A grammar `G` generates word `w` if there is a valid parse tree of `G` with yield `w`. -/
def Generates {N T : Type} (G : OgdenCFG N T) (w : List T) : Prop :=
  ∃ t : ParseTree G, t.yield = w

/-- The language generated by `G`. -/
def Lang {N T : Type} (G : OgdenCFG N T) : List T → Prop :=
  Generates G

/-- A grammar `G` is unambiguous if every word has at most one valid parse tree in `G`. -/
def IsUnambiguous {N T : Type} (G : OgdenCFG N T) : Prop :=
  ∀ (t₁ t₂ : ParseTree G), t₁.yield = t₂.yield → t₁ = t₂

/-- A grammar `G` is ambiguous if some word admits two distinct valid parse trees in `G`. -/
def IsAmbiguous {N T : Type} (G : OgdenCFG N T) : Prop :=
  ∃ (t₁ t₂ : ParseTree G), t₁.yield = t₂.yield ∧ t₁ ≠ t₂

/-- A grammar is ambiguous iff it is not unambiguous. -/
theorem isAmbiguous_iff_not_isUnambiguous {N T : Type} (G : OgdenCFG N T) :
    IsAmbiguous G ↔ ¬ IsUnambiguous G := by
  constructor
  · rintro ⟨t₁, t₂, hy, hne⟩ hu
    exact hne (hu t₁ t₂ hy)
  · intro hnu
    unfold IsUnambiguous at hnu
    push Not at hnu
    exact hnu

/-- A language `L` over `T` is context-free if some finite-nonterminal `OgdenCFG` generates `L`. -/
def IsCFL {T : Type} (L : List T → Prop) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (G : OgdenCFG N T), ∀ w, Lang G w ↔ L w

/-- A language `L` over `T` is an unambiguous CFL if some unambiguous `OgdenCFG` generates `L`. -/
def IsUnambiguousCFL {T : Type} (L : List T → Prop) : Prop :=
  ∃ (N : Type) (_ : Fintype N) (_ : DecidableEq N) (G : OgdenCFG N T),
    IsUnambiguous G ∧ ∀ w, Lang G w ↔ L w

/-- Every unambiguous CFL is a CFL. -/
theorem IsUnambiguousCFL.isCFL {T : Type} {L : List T → Prop} (h : IsUnambiguousCFL L) :
    IsCFL L := by
  rcases h with ⟨N, hF, hD, G, _, hL⟩
  exact ⟨N, hF, hD, G, hL⟩

/-- A language `L` is inherently ambiguous if it is context-free and every CFG generating `L` is
ambiguous. -/
def IsInherentlyAmbiguous {T : Type} (L : List T → Prop) : Prop :=
  IsCFL L ∧ ∀ (N : Type) [Fintype N] [DecidableEq N] (G : OgdenCFG N T),
    (∀ w, Lang G w ↔ L w) → IsAmbiguous G

/-- An inherently ambiguous language is not an unambiguous CFL. -/
theorem IsInherentlyAmbiguous.not_isUnambiguousCFL {T : Type} {L : List T → Prop}
    (h : IsInherentlyAmbiguous L) : ¬ IsUnambiguousCFL L := by
  rintro ⟨N, hF, hD, G, hu, hL⟩
  have hamb := h.2 N G hL
  exact (isAmbiguous_iff_not_isUnambiguous G).mp hamb hu

/-! ## Section 3: One-Hole Tree Contexts, Pumping, and Non-Crossing Subtrees -/

/-- Repeats a list `xs` exactly `n` times by concatenation (`xs^n`). -/
def repeatList {α : Type} : ℕ → List α → List α
  | 0, _ => []
  | n + 1, xs => xs ++ repeatList n xs

/-- Repeating `0` times yields the empty list. -/
@[simp] theorem repeatList_zero {α : Type} (xs : List α) : repeatList 0 xs = [] := rfl

/-- Repeating `1` time yields the original list. -/
@[simp] theorem repeatList_one {α : Type} (xs : List α) : repeatList 1 xs = xs := by
  simp [repeatList]

/-- Step law for `repeatList`. -/
@[simp] theorem repeatList_succ {α : Type} (n : ℕ) (xs : List α) :
    repeatList (n + 1) xs = xs ++ repeatList n xs := rfl

/-- Right-append law for `repeatList`. -/
theorem repeatList_succ_right {α : Type} (n : ℕ) (xs : List α) :
    repeatList (n + 1) xs = repeatList n xs ++ xs := by
  induction n with
  | zero => simp [repeatList]
  | succ k ih =>
      calc repeatList (k + 1 + 1) xs
          = xs ++ repeatList (k + 1) xs := rfl
        _ = xs ++ (repeatList k xs ++ xs) := by rw [ih]
        _ = (xs ++ repeatList k xs) ++ xs := by rw [List.append_assoc]
        _ = repeatList (k + 1) xs ++ xs := rfl

/-- Additive law for `repeatList`: `xs^(m + n) = xs^m ++ xs^n`. -/
theorem repeatList_add {α : Type} (m n : ℕ) (xs : List α) :
    repeatList (m + n) xs = repeatList m xs ++ repeatList n xs := by
  induction m with
  | zero => simp
  | succ k ih =>
      calc repeatList (k + 1 + n) xs
          = repeatList ((k + n) + 1) xs := by rw [Nat.succ_add]
        _ = xs ++ repeatList (k + n) xs := rfl
        _ = xs ++ (repeatList k xs ++ repeatList n xs) := by rw [ih]
        _ = repeatList (k + 1) xs ++ repeatList n xs := by simp [List.append_assoc]

/-- Length of `repeatList n xs` is `n * xs.length`. -/
@[simp] theorem repeatList_length {α : Type} (n : ℕ) (xs : List α) :
    (repeatList n xs).length = n * xs.length := by
  induction n with
  | zero => simp
  | succ k ih =>
      simp only [repeatList_succ, List.length_append, ih, Nat.succ_mul]
      omega

/-- Repeating a singleton `[a]` `n` times equals `List.replicate n a`. -/
theorem repeatList_singleton {α : Type} (n : ℕ) (a : α) :
    repeatList n [a] = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ k ih => simp [repeatList_succ, List.replicate_succ, ih]

/-- Count of an element `a` in `repeatList n xs` is `n * xs.count a`. -/
@[simp] theorem repeatList_count {α : Type} [BEq α] (n : ℕ) (xs : List α) (a : α) :
    (repeatList n xs).count a = n * xs.count a := by
  induction n with
  | zero => simp
  | succ k ih =>
      simp only [repeatList_succ, List.count_append, ih, Nat.succ_mul]
      omega

/-- Mapping a function over `repeatList n xs`. -/
theorem repeatList_map {α β : Type} (f : α → β) (n : ℕ) (xs : List α) :
    (repeatList n xs).map f = repeatList n (xs.map f) := by
  induction n with
  | zero => rfl
  | succ k ih => simp [repeatList_succ, ih]

/-- A one-hole parse-tree context (`RawCtx`), representing a parse tree with a single hole. -/
inductive RawCtx (N T : Type) where
  | hole : RawCtx N T
  | step (A : N) (left : List (RawTree N T)) (sub : RawCtx N T) (right : List (RawTree N T)) :
      RawCtx N T
deriving Repr

/-- Plugs a subtree `t` into the hole of a context `c`. -/
def RawCtx.plug {N T : Type} : RawCtx N T → RawTree N T → RawTree N T
  | .hole, t => t
  | .step A l c r, t => .node A (l ++ c.plug t :: r)

/-- Composes two contexts `c₁` (outer) and `c₂` (inner). -/
def RawCtx.comp {N T : Type} : RawCtx N T → RawCtx N T → RawCtx N T
  | .hole, c₂ => c₂
  | .step A l c₁ r, c₂ => .step A l (c₁.comp c₂) r

/-- Iterates a context `c` with itself `n` times (`c^n`). -/
def RawCtx.iter {N T : Type} : ℕ → RawCtx N T → RawCtx N T
  | 0, _ => .hole
  | n + 1, c => c.comp (c.iter n)

/-- Plugging into a composed context equals nested plugging. -/
@[simp] theorem RawCtx.plug_comp {N T : Type} (c₁ c₂ : RawCtx N T) (t : RawTree N T) :
    (c₁.comp c₂).plug t = c₁.plug (c₂.plug t) := by
  induction c₁ with
  | hole => rfl
  | step A l c r ih => simp [RawCtx.comp, RawCtx.plug, ih]

/-- Associativity of context composition. -/
theorem RawCtx.comp_assoc {N T : Type} (c₁ c₂ c₃ : RawCtx N T) :
    (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  induction c₁ with
  | hole => rfl
  | step A l c r ih => simp [RawCtx.comp, ih]

/-- Root symbol of `c.plug t` given that `t.rootSym = holeSym`. -/
def RawCtx.rootSym {N T : Type} (holeSym : Sym N T) : RawCtx N T → Sym N T
  | .hole => holeSym
  | .step A _ _ _ => .nt A

/-- Root symbol of `c.plug t` equals `c.rootSym t.rootSym`. -/
@[simp] theorem RawCtx.plug_rootSym {N T : Type} (c : RawCtx N T) (t : RawTree N T) :
    (c.plug t).rootSym = c.rootSym t.rootSym := by
  cases c <;> rfl

/-- Left terminal yield accumulated to the left of the hole in `c`. -/
def RawCtx.leftYield {N T : Type} : RawCtx N T → List T
  | .hole => []
  | .step _ l c _ => (l.map RawTree.yield).flatten ++ c.leftYield

/-- Right terminal yield accumulated to the right of the hole in `c`. -/
def RawCtx.rightYield {N T : Type} : RawCtx N T → List T
  | .hole => []
  | .step _ _ c r => c.rightYield ++ (r.map RawTree.yield).flatten

/-- Yield of `c.plug t` is `c.leftYield ++ t.yield ++ c.rightYield`. -/
theorem RawCtx.plug_yield {N T : Type} (c : RawCtx N T) (t : RawTree N T) :
    (c.plug t).yield = c.leftYield ++ t.yield ++ c.rightYield := by
  induction c with
  | hole => simp [RawCtx.plug, RawCtx.leftYield, RawCtx.rightYield]
  | step A l c r ih =>
      simp only [RawCtx.plug, RawTree.yield, RawCtx.leftYield, RawCtx.rightYield,
        List.map_append, List.map_cons, List.flatten_append, List.flatten_cons, ih]
      simp [List.append_assoc]

/-- Left yield of a composed context is the concatenation of left yields. -/
theorem RawCtx.comp_leftYield {N T : Type} (c₁ c₂ : RawCtx N T) :
    (c₁.comp c₂).leftYield = c₁.leftYield ++ c₂.leftYield := by
  induction c₁ with
  | hole => simp [RawCtx.comp, RawCtx.leftYield]
  | step A l c r ih => simp [RawCtx.comp, RawCtx.leftYield, ih, List.append_assoc]

/-- Right yield of a composed context is the reversed concatenation of right yields. -/
theorem RawCtx.comp_rightYield {N T : Type} (c₁ c₂ : RawCtx N T) :
    (c₁.comp c₂).rightYield = c₂.rightYield ++ c₁.rightYield := by
  induction c₁ with
  | hole => simp [RawCtx.comp, RawCtx.rightYield]
  | step A l c r ih => simp [RawCtx.comp, RawCtx.rightYield, ih, List.append_assoc]

/-- Left yield of `c.iter i` is `repeatList i c.leftYield`. -/
theorem RawCtx.iter_leftYield {N T : Type} (i : ℕ) (c : RawCtx N T) :
    (c.iter i).leftYield = repeatList i c.leftYield := by
  induction i with
  | zero => rfl
  | succ k ih => simp [RawCtx.iter, RawCtx.comp_leftYield, ih, repeatList_succ]

/-- Right yield of `c.iter i` is `repeatList i c.rightYield`. -/
theorem RawCtx.iter_rightYield {N T : Type} (i : ℕ) (c : RawCtx N T) :
    (c.iter i).rightYield = repeatList i c.rightYield := by
  induction i with
  | zero => rfl
  | succ k ih =>
      simp only [RawCtx.iter, RawCtx.comp_rightYield, ih]
      exact (repeatList_succ_right k c.rightYield).symm

/-- Yield of plugging `t` into `c.iter i` is `v^i ++ w ++ x^i`. -/
theorem RawCtx.iter_plug_yield {N T : Type} (i : ℕ) (c : RawCtx N T) (t : RawTree N T) :
    ((c.iter i).plug t).yield =
      repeatList i c.leftYield ++ t.yield ++ repeatList i c.rightYield := by
  rw [RawCtx.plug_yield, RawCtx.iter_leftYield, RawCtx.iter_rightYield]

/-- Maps a function over all terminal leaves inside a `RawCtx`. -/
def RawCtx.mapTerm {N T₁ T₂ : Type} (f : T₁ → T₂) : RawCtx N T₁ → RawCtx N T₂
  | .hole => .hole
  | .step A l c r =>
      .step A (l.map (RawTree.mapTerm f)) (c.mapTerm f) (r.map (RawTree.mapTerm f))

/-- Mapping terminals commutes with `RawCtx.plug`. -/
theorem RawCtx.mapTerm_plug {N T₁ T₂ : Type} (f : T₁ → T₂) (c : RawCtx N T₁)
    (t : RawTree N T₁) :
    (c.plug t).mapTerm f = (c.mapTerm f).plug (t.mapTerm f) := by
  induction c with
  | hole => rfl
  | step A l c r ih =>
      simp [RawCtx.plug, RawCtx.mapTerm, RawTree.mapTerm, List.map_append, List.map_cons, ih]

/-- Mapping terminals commutes with `RawCtx.leftYield`. -/
theorem RawCtx.mapTerm_leftYield {N T₁ T₂ : Type} (f : T₁ → T₂) (c : RawCtx N T₁) :
    (c.mapTerm f).leftYield = c.leftYield.map f := by
  induction c with
  | hole => rfl
  | step A l c r ih =>
      simp only [RawCtx.mapTerm, RawCtx.leftYield, List.map_append, ih, List.map_flatten,
        List.map_map]
      congr 2
      have haux : ∀ xs : List (RawTree N T₁),
          xs.map (RawTree.yield ∘ RawTree.mapTerm f) = xs.map (List.map f ∘ RawTree.yield) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x rest ihr =>
            simp [Function.comp_apply, RawTree.mapTerm_yield, ihr]
      exact haux l

/-- Mapping terminals commutes with `RawCtx.rightYield`. -/
theorem RawCtx.mapTerm_rightYield {N T₁ T₂ : Type} (f : T₁ → T₂) (c : RawCtx N T₁) :
    (c.mapTerm f).rightYield = c.rightYield.map f := by
  induction c with
  | hole => rfl
  | step A l c r ih =>
      simp only [RawCtx.mapTerm, RawCtx.rightYield, List.map_append, ih, List.map_flatten,
        List.map_map]
      congr 2
      have haux : ∀ xs : List (RawTree N T₁),
          xs.map (RawTree.yield ∘ RawTree.mapTerm f) = xs.map (List.map f ∘ RawTree.yield) := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x rest ihr =>
            simp [Function.comp_apply, RawTree.mapTerm_yield, ihr]
      exact haux r

/-- Mapping terminals preserves `RawCtx.rootSym` on nonterminal holes. -/
theorem RawCtx.mapTerm_rootSym {N T₁ T₂ : Type} (f : T₁ → T₂) (A B : N) (c : RawCtx N T₁)
    (h : c.rootSym (.nt A) = .nt B) : (c.mapTerm f).rootSym (.nt A) = .nt B := by
  cases c with
  | hole => simpa [RawCtx.mapTerm, RawCtx.rootSym] using h
  | step C l sub r => simpa [RawCtx.mapTerm, RawCtx.rootSym] using h

/-- Mapping terminals commutes with `RawTree.rootSym` when the root is a nonterminal. -/
theorem RawTree.mapTerm_rootSym_nt {N T₁ T₂ : Type} (f : T₁ → T₂) (t : RawTree N T₁) (A : N)
    (h : t.rootSym = .nt A) : (t.mapTerm f).rootSym = .nt A := by
  cases t with
  | leaf a => simp [RawTree.rootSym] at h
  | node B cs =>
      simp only [RawTree.rootSym, Sym.nt.injEq] at h
      subst h
      simp [RawTree.mapTerm, RawTree.rootSym]

/-- Validity of a one-hole context `c` in grammar `G` when its hole expects `holeSym`. -/
def RawCtx.Valid {N T : Type} (G : OgdenCFG N T) (holeSym : Sym N T) : RawCtx N T → Prop
  | .hole => True
  | .step A l c r =>
      (A, l.map RawTree.rootSym ++ c.rootSym holeSym :: r.map RawTree.rootSym) ∈ G.rules ∧
      (∀ t ∈ l, t.Valid G) ∧ c.Valid G holeSym ∧ (∀ t ∈ r, t.Valid G)

/-- Plugging a valid tree with matching root symbol into a valid context yields a valid tree. -/
theorem RawCtx.plug_valid {N T : Type} {G : OgdenCFG N T} {s : Sym N T}
    {c : RawCtx N T} {t : RawTree N T}
    (hc : c.Valid G s) (ht : t.Valid G) (hroot : t.rootSym = s) :
    (c.plug t).Valid G := by
  induction c with
  | hole => exact ht
  | step A l c r ih =>
      rcases hc with ⟨hrule, hl, hc', hr⟩
      simp only [RawCtx.plug, RawTree.Valid]
      refine ⟨?_, ?_⟩
      · simp only [List.map_append, List.map_cons, RawCtx.plug_rootSym, hroot]
        exact hrule
      · intro x hx
        simp only [List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact hl x hx
        · exact ih hc'
        · exact hr x hx

/-- Conversely, if `c.plug t` is valid in `G`, then both `c` (at `t.rootSym`) and `t` are valid. -/
theorem RawCtx.valid_of_plug_valid {N T : Type} {G : OgdenCFG N T}
    {c : RawCtx N T} {t : RawTree N T} (h : (c.plug t).Valid G) :
    c.Valid G t.rootSym ∧ t.Valid G := by
  induction c with
  | hole => exact ⟨trivial, h⟩
  | step A l c r ih =>
      simp only [RawCtx.plug, RawTree.Valid] at h
      rcases h with ⟨hrule, hcs⟩
      have hsub : (c.plug t).Valid G := hcs (c.plug t) (by simp)
      rcases ih hsub with ⟨hc, ht⟩
      refine ⟨⟨?_, ?_, hc, ?_⟩, ht⟩
      · simpa [List.map_append, List.map_cons, RawCtx.plug_rootSym] using hrule
      · intro x hx; exact hcs x (by simp [hx])
      · intro x hx; exact hcs x (by simp [hx])

/-- Composition of two valid contexts whose interface symbol matches is valid. -/
theorem RawCtx.comp_valid {N T : Type} {G : OgdenCFG N T} {s₁ s₂ : Sym N T}
    {c₁ c₂ : RawCtx N T}
    (h₁ : c₁.Valid G s₁) (h₂ : c₂.Valid G s₂) (hroot : c₂.rootSym s₂ = s₁) :
    (c₁.comp c₂).Valid G s₂ := by
  induction c₁ with
  | hole => exact h₂
  | step A l c r ih =>
      rcases h₁ with ⟨hrule, hl, hc', hr⟩
      have hcr : (c.comp c₂).rootSym s₂ = c.rootSym s₁ := by
        cases c with
        | hole => exact hroot
        | step _ _ _ _ => rfl
      refine ⟨?_, hl, ih hc', hr⟩
      rw [hcr]
      exact hrule

/-- Root symbol of `c.iter i` is `s` whenever `c.rootSym s = s`. -/
theorem RawCtx.iter_rootSym {N T : Type} {s : Sym N T} {c : RawCtx N T}
    (hroot : c.rootSym s = s) (i : ℕ) :
    (c.iter i).rootSym s = s := by
  induction i with
  | zero => rfl
  | succ k ih =>
      cases c with
      | hole => exact ih
      | step A l sub r => exact hroot

/-- Any `i`-fold iteration of a self-matching valid context is valid. -/
theorem RawCtx.iter_valid {N T : Type} {G : OgdenCFG N T} {s : Sym N T} {c : RawCtx N T}
    (hc : c.Valid G s) (hroot : c.rootSym s = s) (i : ℕ) :
    (c.iter i).Valid G s := by
  induction i with
  | zero => trivial
  | succ k ih =>
      exact RawCtx.comp_valid hc ih (RawCtx.iter_rootSym hroot k)

/-- Pumped raw parse tree obtained by iterating `mid` exactly `i` times between `outer` and
`inner`. -/
def pumpRawTree {N T : Type} (outer mid : RawCtx N T) (inner : RawTree N T) (i : ℕ) :
    RawTree N T :=
  outer.plug ((mid.iter i).plug inner)

/-- Yield of `pumpRawTree outer mid inner i` is `u ++ v^i ++ w ++ x^i ++ y`. -/
theorem pumpRawTree_yield {N T : Type} (outer mid : RawCtx N T) (inner : RawTree N T) (i : ℕ) :
    (pumpRawTree outer mid inner i).yield =
      outer.leftYield ++ repeatList i mid.leftYield ++ inner.yield ++
      repeatList i mid.rightYield ++ outer.rightYield := by
  simp only [pumpRawTree, RawCtx.plug_yield, RawCtx.iter_leftYield, RawCtx.iter_rightYield,
    List.append_assoc]

/-- Constructs the `i`-th pumped valid `ParseTree G` from a valid context decomposition. -/
def pumpTree {N T : Type} {G : OgdenCFG N T} {A : N}
    (outer mid : RawCtx N T) (inner : RawTree N T)
    (hOuterV : outer.Valid G (.nt A))
    (hOuterR : outer.rootSym (.nt A) = .nt G.start)
    (hMidV : mid.Valid G (.nt A))
    (hMidR : mid.rootSym (.nt A) = .nt A)
    (hInnerV : inner.Valid G)
    (hInnerR : inner.rootSym = .nt A)
    (i : ℕ) : ParseTree G where
  tree := pumpRawTree outer mid inner i
  root_eq := by
    simp only [pumpRawTree, RawCtx.plug_rootSym, hInnerR, RawCtx.iter_rootSym hMidR i, hOuterR]
  valid :=
    RawCtx.plug_valid hOuterV
      (RawCtx.plug_valid (RawCtx.iter_valid hMidV hMidR i) hInnerV hInnerR)
      (by simp only [RawCtx.plug_rootSym, hInnerR, RawCtx.iter_rootSym hMidR i])

/-- Yield of `pumpTree ... i` is `u ++ v^i ++ w ++ x^i ++ y`. -/
theorem pumpTree_yield {N T : Type} {G : OgdenCFG N T} {A : N}
    (outer mid : RawCtx N T) (inner : RawTree N T)
    (hOuterV : outer.Valid G (.nt A))
    (hOuterR : outer.rootSym (.nt A) = .nt G.start)
    (hMidV : mid.Valid G (.nt A))
    (hMidR : mid.rootSym (.nt A) = .nt A)
    (hInnerV : inner.Valid G)
    (hInnerR : inner.rootSym = .nt A)
    (i : ℕ) :
    (pumpTree outer mid inner hOuterV hOuterR hMidV hMidR hInnerV hInnerR i).yield =
      outer.leftYield ++ repeatList i mid.leftYield ++ inner.yield ++
      repeatList i mid.rightYield ++ outer.rightYield :=
  pumpRawTree_yield outer mid inner i

/-- Additive leaf weight of a terminal word. -/
def listWeight {T : Type} (w : T → ℕ) (xs : List T) : ℕ :=
  (xs.map w).sum

/-- `listWeight` is additive over list concatenation. -/
@[simp] theorem listWeight_append {T : Type} (w : T → ℕ) (xs ys : List T) :
    listWeight w (xs ++ ys) = listWeight w xs + listWeight w ys := by
  simp [listWeight]

/-- `listWeight` of a flattened list equals the sum of weights of its parts. -/
theorem listWeight_flatten {T : Type} (w : T → ℕ) (xss : List (List T)) :
    listWeight w xss.flatten = (xss.map (listWeight w)).sum := by
  induction xss with
  | nil => simp [listWeight]
  | cons xs rest ih => simp [ih]

/-- Any subtree inside a context has additive weight at most the weight of the whole tree. -/
theorem listWeight_subtree_le {N T : Type} (w : T → ℕ) (c : RawCtx N T) (t : RawTree N T) :
    listWeight w t.yield ≤ listWeight w (c.plug t).yield := by
  rw [RawCtx.plug_yield]
  simp only [listWeight_append]
  omega

/-- Helper: splitting `l₁ ++ a :: r₁ = l₂ ++ b :: r₂` when `l₁.length < l₂.length`. -/
private theorem list_split_lt {α : Type} {l₁ r₁ l₂ r₂ : List α} {a b : α}
    (heq : l₁ ++ a :: r₁ = l₂ ++ b :: r₂) (hlt : l₁.length < l₂.length) :
    ∃ mid : List α, l₂ = l₁ ++ a :: mid := by
  induction l₁ generalizing l₂ with
  | nil =>
      cases l₂ with
      | nil => simp at hlt
      | cons x xs =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          exact ⟨xs, by simp [heq.1]⟩
  | cons x xs ih =>
      cases l₂ with
      | nil => simp at hlt
      | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlt
          rcases ih heq.2 hlt with ⟨mid, rfl⟩
          exact ⟨mid, by simp [heq.1]⟩

/-- **Non-Crossing Subtree Trichotomy:** Whenever a single `RawTree` decomposes in two ways as
`c₁.plug s₁ = c₂.plug s₂`, either `s₂` is a subtree of `s₁`, or `s₁` is a subtree of `s₂`, or `s₁`
and `s₂` lie in disjoint branches whose additive leaf weights sum to at most the whole tree's
weight. -/
theorem rawTree_no_crossing_subtrees {N T : Type} (w : T → ℕ)
    (c₁ c₂ : RawCtx N T) (s₁ s₂ : RawTree N T)
    (heq : c₁.plug s₁ = c₂.plug s₂) :
    (∃ c : RawCtx N T, s₁ = c.plug s₂) ∨
    (∃ c : RawCtx N T, s₂ = c.plug s₁) ∨
    listWeight w s₁.yield + listWeight w s₂.yield ≤ listWeight w (c₁.plug s₁).yield := by
  induction c₁ generalizing c₂ with
  | hole =>
      exact Or.inl ⟨c₂, heq⟩
  | step A₁ l₁ sub₁ r₁ ih =>
      cases c₂ with
      | hole =>
          exact Or.inr (Or.inl ⟨.step A₁ l₁ sub₁ r₁, heq.symm⟩)
      | step A₂ l₂ sub₂ r₂ =>
          simp only [RawCtx.plug, RawTree.node.injEq] at heq
          rcases heq with ⟨rfl, hlist⟩
          rcases Nat.lt_trichotomy l₁.length l₂.length with hlt | hlen | hgt
          · rcases list_split_lt hlist hlt with ⟨mid, rfl⟩
            right; right
            have h1 := listWeight_subtree_le w sub₁ s₁
            have h2 := listWeight_subtree_le w sub₂ s₂
            have htot :
                listWeight w ((RawCtx.step A₁ l₁ sub₁ r₁).plug s₁).yield =
                listWeight w (((l₁ ++ sub₁.plug s₁ :: mid) ++ sub₂.plug s₂ :: r₂).map
                  RawTree.yield).flatten := by
              simp only [RawCtx.plug, RawTree.yield]
              rw [hlist]
            rw [htot]
            simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
              listWeight_append]
            omega
          · have hparts := List.append_inj hlist hlen
            rcases hparts with ⟨rfl, htail⟩
            simp only [List.cons.injEq] at htail
            rcases ih sub₂ htail.1 with hnest1 | hnest2 | hdisj
            · exact Or.inl hnest1
            · exact Or.inr (Or.inl hnest2)
            · right; right
              have hsub_le : listWeight w (sub₁.plug s₁).yield ≤
                  listWeight w ((RawCtx.step A₁ l₁ sub₁ r₁).plug s₁).yield := by
                simp only [RawCtx.plug, RawTree.yield, List.map_append, List.map_cons,
                  List.flatten_append, List.flatten_cons, listWeight_append]
                omega
              omega
          · rcases list_split_lt hlist.symm hgt with ⟨mid, rfl⟩
            right; right
            have h1 := listWeight_subtree_le w sub₁ s₁
            have h2 := listWeight_subtree_le w sub₂ s₂
            simp only [RawCtx.plug, RawTree.yield, List.map_append, List.map_cons,
              List.flatten_append, List.flatten_cons, listWeight_append]
            omega

/-! ## Section 4: Distinguished Positions, Branch Points, and Ogden's Spine Lemma -/

/-- Annotates a `RawTree` left-to-right with Boolean distinguished-position flags from `mask`,
returning the marked tree and any unconsumed suffix of `mask`. -/
def annotateTreeGo {N T : Type} :
    RawTree N T → List Bool → RawTree N (T × Bool) × List Bool
  | .leaf a, [] => (.leaf (a, false), [])
  | .leaf a, b :: bs => (.leaf (a, b), bs)
  | .node A cs, mask =>
      let res := annotateListGo cs mask
      (.node A res.1, res.2)
where
  -- Helper threading `mask` through a list of sibling subtrees.
  annotateListGo : List (RawTree N T) → List Bool → List (RawTree N (T × Bool)) × List Bool
    | [], mask => ([], mask)
    | t :: ts, mask =>
        let r1 := annotateTreeGo t mask
        let r2 := annotateListGo ts r1.2
        (r1.1 :: r2.1, r2.2)

/-- Annotates every leaf of `t` with the corresponding Boolean flag in `mask`. -/
def annotateTree {N T : Type} (t : RawTree N T) (mask : List Bool) : RawTree N (T × Bool) :=
  (annotateTreeGo t mask).1

/-- Erases Boolean marks from a marked tree back to the underlying `RawTree N T`. -/
def eraseMarks {N T : Type} (mt : RawTree N (T × Bool)) : RawTree N T :=
  mt.mapTerm Prod.fst

/-- Erases Boolean marks from a marked context back to `RawCtx N T`. -/
def eraseMarksCtx {N T : Type} (mc : RawCtx N (T × Bool)) : RawCtx N T :=
  mc.mapTerm Prod.fst

/-- Specification of `annotateTreeGo`: erasure recovers the original tree, yield equals `zip` with
`mask.take`, and the remainder equals `mask.drop`. -/
private theorem annotateTreeGo_spec {N T : Type} (t : RawTree N T) :
    ∀ mask : List Bool, t.yield.length ≤ mask.length →
      (annotateTreeGo t mask).1.mapTerm Prod.fst = t ∧
      (annotateTreeGo t mask).1.yield = t.yield.zip (mask.take t.yield.length) ∧
      (annotateTreeGo t mask).2 = mask.drop t.yield.length := by
  refine RawTree.ind
    (P := fun t => ∀ mask : List Bool, t.yield.length ≤ mask.length →
      (annotateTreeGo t mask).1.mapTerm Prod.fst = t ∧
      (annotateTreeGo t mask).1.yield = t.yield.zip (mask.take t.yield.length) ∧
      (annotateTreeGo t mask).2 = mask.drop t.yield.length) ?_ ?_ t
  · intro a mask hlen
    cases mask with
    | nil => simp [RawTree.yield] at hlen
    | cons b bs => simp [annotateTreeGo, RawTree.mapTerm, RawTree.yield]
  · intro A cs ih mask hlen
    have hlist : ∀ (l : List (RawTree N T)) (m : List Bool),
        (∀ c ∈ l, ∀ m', c.yield.length ≤ m'.length →
          (annotateTreeGo c m').1.mapTerm Prod.fst = c ∧
          (annotateTreeGo c m').1.yield = c.yield.zip (m'.take c.yield.length) ∧
          (annotateTreeGo c m').2 = m'.drop c.yield.length) →
        (l.map RawTree.yield).flatten.length ≤ m.length →
        (annotateTreeGo.annotateListGo l m).1.map (RawTree.mapTerm Prod.fst) = l ∧
        ((annotateTreeGo.annotateListGo l m).1.map RawTree.yield).flatten =
          (l.map RawTree.yield).flatten.zip (m.take (l.map RawTree.yield).flatten.length) ∧
        (annotateTreeGo.annotateListGo l m).2 =
          m.drop (l.map RawTree.yield).flatten.length := by
      intro l
      induction l with
      | nil =>
          intro m _ _
          simp [annotateTreeGo.annotateListGo]
      | cons c rest ihr =>
          intro m hc hm
          simp only [List.map_cons, List.flatten_cons, List.length_append] at hm
          have h1 := hc c List.mem_cons_self m (by omega)
          have hlen2 :
              (rest.map RawTree.yield).flatten.length ≤ (annotateTreeGo c m).2.length := by
            rw [h1.2.2, List.length_drop]; omega
          have h2 := ihr (annotateTreeGo c m).2
            (fun x hx => hc x (List.mem_cons_of_mem _ hx)) hlen2
          refine ⟨?_, ?_, ?_⟩
          · simp [annotateTreeGo.annotateListGo, h1.1, h2.1]
          · simp only [annotateTreeGo.annotateListGo, List.map_cons, List.flatten_cons,
              List.length_append]
            rw [h1.2.1, h2.2.1, h1.2.2, List.take_add,
              List.zip_append (by rw [List.length_take]; omega)]
          · simp only [annotateTreeGo.annotateListGo, List.map_cons, List.flatten_cons,
              List.length_append]
            rw [h2.2.2, h1.2.2, List.drop_drop, Nat.add_comm]
    simp only [RawTree.yield] at hlen ⊢
    have hres := hlist cs mask ih hlen
    refine ⟨?_, ?_, ?_⟩
    · simp [annotateTreeGo, RawTree.mapTerm, hres.1]
    · simp [annotateTreeGo, RawTree.yield, hres.2.1]
    · simp [annotateTreeGo, hres.2.2]

/-- Erasing marks from `annotateTree t mask` recovers `t` whenever `mask.length = t.yield.length`. -/
theorem eraseMarks_annotateTree {N T : Type} (t : RawTree N T) (mask : List Bool)
    (hlen : mask.length = t.yield.length) :
    eraseMarks (annotateTree t mask) = t :=
  (annotateTreeGo_spec t mask (by omega)).1

/-- The yield of `annotateTree t mask` equals `t.yield.zip mask` when
`mask.length = t.yield.length`. -/
theorem annotateTree_yield {N T : Type} (t : RawTree N T) (mask : List Bool)
    (hlen : mask.length = t.yield.length) :
    (annotateTree t mask).yield = t.yield.zip mask := by
  have h := (annotateTreeGo_spec t mask (by omega)).2.1
  rw [← hlen, List.take_length] at h
  exact h

/-- Number of distinguished (marked) leaves in a marked tree. -/
def markedCount {N T : Type} : RawTree N (T × Bool) → ℕ
  | .leaf (_, b) => if b then 1 else 0
  | .node _ cs => (cs.map markedCount).sum

/-- `markedCount mt` equals the count of `true` flags in `mt.yield`. -/
theorem markedCount_eq_yield_count {N T : Type} (mt : RawTree N (T × Bool)) :
    markedCount mt = (mt.yield.map Prod.snd).count true := by
  refine RawTree.ind (P := fun mt => markedCount mt = (mt.yield.map Prod.snd).count true) ?_ ?_ mt
  · rintro ⟨a, b⟩
    cases b <;> simp [markedCount, RawTree.yield]
  · intro A cs ih
    simp only [markedCount, RawTree.yield]
    have haux : ∀ l : List (RawTree N (T × Bool)),
        (∀ c ∈ l, markedCount c = (c.yield.map Prod.snd).count true) →
        (l.map markedCount).sum = (((l.map RawTree.yield).flatten).map Prod.snd).count true := by
      intro l hl
      induction l with
      | nil => simp
      | cons x xs ihr =>
          simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.map_append,
            List.count_append]
          rw [hl x List.mem_cons_self, ihr (fun c hc => hl c (List.mem_cons_of_mem _ hc))]
    exact haux cs ih

/-- Number of distinguished leaves strictly inside the sibling subtrees of a marked context `mc`. -/
def ctxMarkedCount {N T : Type} (mc : RawCtx N (T × Bool)) : ℕ :=
  (mc.leftYield.map Prod.snd).count true + (mc.rightYield.map Prod.snd).count true

/-- `markedCount (mc.plug t) = ctxMarkedCount mc + markedCount t`. -/
theorem markedCount_plug {N T : Type} (mc : RawCtx N (T × Bool)) (t : RawTree N (T × Bool)) :
    markedCount (mc.plug t) = ctxMarkedCount mc + markedCount t := by
  rw [markedCount_eq_yield_count, markedCount_eq_yield_count, RawCtx.plug_yield]
  simp only [ctxMarkedCount, List.map_append, List.count_append]
  omega

/-- `ctxMarkedCount` is additive under context composition. -/
theorem ctxMarkedCount_comp {N T : Type} (c₁ c₂ : RawCtx N (T × Bool)) :
    ctxMarkedCount (c₁.comp c₂) = ctxMarkedCount c₁ + ctxMarkedCount c₂ := by
  simp only [ctxMarkedCount, RawCtx.comp_leftYield, RawCtx.comp_rightYield,
    List.map_append, List.count_append]
  omega

/-- Predicate identifying an Ogden **branch point** (B-node): an internal node with at least two
distinct children containing distinguished leaves. -/
def isBranchPoint {N T : Type} : RawTree N (T × Bool) → Prop
  | .leaf _ => False
  | .node _ cs => 2 ≤ (cs.filter (fun c => decide (0 < markedCount c))).length

/-- Decidable check for `isBranchPoint`. -/
def isBranchPointBool {N T : Type} : RawTree N (T × Bool) → Bool
  | .leaf _ => false
  | .node _ cs => decide (2 ≤ (cs.filter (fun c => decide (0 < markedCount c))).length)

/-- Splits a nonempty list of marked trees into `(left, best, right)` where `best` maximizes
`markedCount`. -/
def splitMaxMarked {N T : Type} :
    List (RawTree N (T × Bool)) →
      Option (List (RawTree N (T × Bool)) × RawTree N (T × Bool) × List (RawTree N (T × Bool)))
  | [] => none
  | t :: ts =>
      match splitMaxMarked ts with
      | none => some ([], t, [])
      | some (l, best, r) =>
          if markedCount best ≤ markedCount t then
            some ([], t, ts)
          else
            some (t :: l, best, r)

/-- On any nonempty list, `splitMaxMarked` returns `some`. -/
theorem splitMaxMarked_isSome {N T : Type} {cs : List (RawTree N (T × Bool))} (h : cs ≠ []) :
    ∃ l best r, splitMaxMarked cs = some (l, best, r) := by
  cases cs with
  | nil => exact absurd rfl h
  | cons t ts =>
      simp only [splitMaxMarked]
      cases splitMaxMarked ts with
      | none => exact ⟨[], t, [], rfl⟩
      | some p =>
          by_cases hcmp : markedCount p.2.1 ≤ markedCount t
          · exact ⟨[], t, ts, by simp [hcmp]⟩
          · exact ⟨t :: p.1, p.2.1, p.2.2, by simp [hcmp]⟩

/-- Exact specification of `splitMaxMarked`: on a nonempty list it returns a valid split whose
chosen element has maximum `markedCount`. -/
theorem splitMaxMarked_spec {N T : Type} :
    ∀ cs : List (RawTree N (T × Bool)),
      (cs = [] → splitMaxMarked cs = none) ∧
      (∀ l best r, splitMaxMarked cs = some (l, best, r) →
        cs = l ++ best :: r ∧ ∀ c ∈ cs, markedCount c ≤ markedCount best)
  | [] => ⟨fun _ => rfl, (fun _ _ _ h => by cases h)⟩
  | t :: ts => by
      refine ⟨(fun h => by cases h), ?_⟩
      intro l best r h
      simp only [splitMaxMarked] at h
      cases hts : splitMaxMarked ts with
      | none =>
          rw [hts] at h
          cases h
          have hnil : ts = [] := by
            by_contra hne
            rcases splitMaxMarked_isSome hne with ⟨l', b', r', hsome⟩
            rw [hsome] at hts
            cases hts
          subst hnil
          exact ⟨rfl, fun c hc => by simp at hc; subst hc; exact le_refl _⟩
      | some p =>
          rcases p with ⟨l', b', r'⟩
          rw [hts] at h
          have ih := (splitMaxMarked_spec ts).2 l' b' r' hts
          by_cases hcmp : markedCount b' ≤ markedCount t
          · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            refine ⟨rfl, ?_⟩
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hts'
            · exact le_refl _
            · exact le_trans (ih.2 c hts') hcmp
          · simp only [hcmp, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl, rfl⟩
            refine ⟨by simp [ih.1], ?_⟩
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hts'
            · omega
            · exact ih.2 c hts'

/-- Helper: any element of a list of natural numbers is bounded by the list sum. -/
private theorem list_le_sum_of_mem {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
      simp only [List.sum_cons]
      rcases List.mem_cons.mp h with rfl | hys
      · omega
      · have := ih hys; omega

/-- Helper: if `cs = l ++ best :: r` and `cs` has at least two elements with `0 < markedCount`,
then at least one element of `l` or `r` has `0 < markedCount`. -/
private theorem exists_sibling_marked_of_branch {N T : Type}
    {l r : List (RawTree N (T × Bool))} {best : RawTree N (T × Bool)}
    (hbr : 2 ≤ ((l ++ best :: r).filter (fun c => decide (0 < markedCount c))).length) :
    0 < (l.map markedCount).sum + (r.map markedCount).sum := by
  rw [List.filter_append, List.filter_cons, List.length_append] at hbr
  by_cases h0 : (l.filter (fun c => decide (0 < markedCount c))).length > 0
  · obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos h0
    rw [List.mem_filter] at hc
    have hpos : 0 < markedCount c := of_decide_eq_true hc.2
    have hle : markedCount c ≤ (l.map markedCount).sum :=
      list_le_sum_of_mem (List.mem_map_of_mem hc.1)
    omega
  · have hr : (r.filter (fun c => decide (0 < markedCount c))).length > 0 := by
      by_cases hb : 0 < markedCount best
      · simp [hb] at hbr; omega
      · simp [hb] at hbr; omega
    obtain ⟨c, hc⟩ := List.exists_mem_of_length_pos hr
    rw [List.mem_filter] at hc
    have hpos : 0 < markedCount c := of_decide_eq_true hc.2
    have hle : markedCount c ≤ (r.map markedCount).sum :=
      list_le_sum_of_mem (List.mem_map_of_mem hc.1)
    omega

/-- Helper: if every element of a list of natural numbers is `0`, its sum is `0`. -/
private theorem list_sum_eq_zero_of_all {l : List ℕ} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.sum_cons, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Helper: if `cs = l ++ best :: r`, `best` maximizes `markedCount`, and `cs` has `< 2` marked
children, then all elements of `l` and `r` have `markedCount = 0`. -/
private theorem siblings_zero_of_not_branch {N T : Type}
    {l r : List (RawTree N (T × Bool))} {best : RawTree N (T × Bool)}
    (hmax : ∀ c ∈ l ++ best :: r, markedCount c ≤ markedCount best)
    (hnbr : ¬ 2 ≤ ((l ++ best :: r).filter (fun c => decide (0 < markedCount c))).length) :
    (l.map markedCount).sum = 0 ∧ (r.map markedCount).sum = 0 := by
  have hbest_pos_or : markedCount best = 0 ∨ 0 < markedCount best := by omega
  rcases hbest_pos_or with hzero | hpos
  · constructor
    · apply list_sum_eq_zero_of_all
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      have := hmax c (by simp [hc]); omega
    · apply list_sum_eq_zero_of_all
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      have := hmax c (by simp [hc]); omega
  · simp only [List.filter_append, List.filter_cons, decide_eq_true hpos, ↓reduceIte,
      List.length_append, List.length_cons] at hnbr
    have hl0 : (l.filter (fun c => decide (0 < markedCount c))).length = 0 := by omega
    have hr0 : (r.filter (fun c => decide (0 < markedCount c))).length = 0 := by omega
    constructor
    · apply list_sum_eq_zero_of_all
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      by_contra hne
      have hcpos : 0 < markedCount c := by omega
      have hmem : c ∈ l.filter (fun c => decide (0 < markedCount c)) :=
        List.mem_filter.mpr ⟨hc, decide_eq_true hcpos⟩
      have := List.length_pos_of_mem hmem
      omega
    · apply list_sum_eq_zero_of_all
      intro x hx
      rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
      by_contra hne
      have hcpos : 0 < markedCount c := by omega
      have hmem : c ∈ r.filter (fun c => decide (0 < markedCount c)) :=
        List.mem_filter.mpr ⟨hc, decide_eq_true hcpos⟩
      have := List.length_pos_of_mem hmem
      omega

/-- Helper: sum of a list bounded by `length * bound`. -/
private theorem sum_map_le_length_mul {α : Type} (l : List α) (f : α → ℕ) (M : ℕ)
    (h : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have hx := h x List.mem_cons_self
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      omega

/-- Number of branch points along the greedy maximum-marked-child spine from the root of `mt` to a
leaf. -/
def greedyBranchCount {N T : Type} : RawTree N (T × Bool) → ℕ
  | .leaf _ => 0
  | .node A cs =>
      match hsplit : splitMaxMarked cs with
      | none => 0
      | some (l, best, r) =>
          have hmem : best ∈ cs := by
            rw [(splitMaxMarked_spec cs).2 l best r hsplit |>.1]
            simp
          have _ : sizeOf best < sizeOf (RawTree.node A cs) := sizeOf_lt_node hmem
          (if 2 ≤ (cs.filter (fun c => decide (0 < markedCount c))).length then 1 else 0) +
            greedyBranchCount best
termination_by mt => sizeOf mt

/-- Unfolding lemma for `greedyBranchCount` on a node with empty child list. -/
theorem greedyBranchCount_node_none {N T : Type} (A : N) (cs : List (RawTree N (T × Bool)))
    (h : splitMaxMarked cs = none) : greedyBranchCount (.node A cs) = 0 := by
  rw [greedyBranchCount]
  split
  · rfl
  · rename_i l best r h'
    rw [h] at h'
    cases h'

/-- Unfolding lemma for `greedyBranchCount` on a node with nonempty child list split. -/
theorem greedyBranchCount_node_some {N T : Type} (A : N) (cs : List (RawTree N (T × Bool)))
    {l r : List (RawTree N (T × Bool))} {best : RawTree N (T × Bool)}
    (h : splitMaxMarked cs = some (l, best, r)) :
    greedyBranchCount (.node A cs) =
      (if 2 ≤ (cs.filter (fun c => decide (0 < markedCount c))).length then 1 else 0) +
        greedyBranchCount best := by
  rw [greedyBranchCount]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i l' best' r' h'
    rw [h] at h'
    cases h'
    rfl

/-- **Ogden's Branch-Point Bound:** In any marked tree with maximum branching `≤ b`, the number of
marked leaves is at most `b ^ greedyBranchCount mt`. -/
theorem markedCount_le_pow_greedyBranchCount {N T : Type} {b : ℕ}
    (mt : RawTree N (T × Bool)) (hbr : mt.maxBranching ≤ b) :
    markedCount mt ≤ b ^ greedyBranchCount mt := by
  refine RawTree.ind
    (P := fun mt => mt.maxBranching ≤ b → markedCount mt ≤ b ^ greedyBranchCount mt) ?_ ?_ mt hbr
  · rintro ⟨a, flag⟩ _
    cases flag <;> simp [markedCount, greedyBranchCount]
  · intro A cs ih hbr
    cases hsplit : splitMaxMarked cs with
    | none =>
        have hnil : cs = [] := by
          by_contra hne
          rcases splitMaxMarked_isSome hne with ⟨l, best, r, hsome⟩
          rw [hsome] at hsplit
          cases hsplit
        subst hnil
        simp [markedCount]
    | some p =>
        rcases p with ⟨l, best, r⟩
        have hspec := (splitMaxMarked_spec cs).2 l best r hsplit
        have hmem : best ∈ cs := by rw [hspec.1]; simp
        have hcs_len : cs.length ≤ b := by
          simp only [RawTree.maxBranching, Nat.max_le] at hbr
          exact hbr.1
        have hbest_br : best.maxBranching ≤ b := by
          simp only [RawTree.maxBranching, Nat.max_le, foldr_max_le_iff] at hbr
          exact hbr.2 best.maxBranching (List.mem_map_of_mem hmem)
        have hbest_le := ih best hmem hbest_br
        rw [greedyBranchCount_node_some A cs hsplit]
        simp only [markedCount]
        by_cases hbp : 2 ≤ (cs.filter (fun c => decide (0 < markedCount c))).length
        · simp only [hbp, ↓reduceIte]
          have hsum : (cs.map markedCount).sum ≤ cs.length * markedCount best :=
            sum_map_le_length_mul cs markedCount (markedCount best) hspec.2
          calc (cs.map markedCount).sum
              ≤ cs.length * markedCount best := hsum
            _ ≤ b * markedCount best := Nat.mul_le_mul_right _ hcs_len
            _ ≤ b * b ^ greedyBranchCount best := Nat.mul_le_mul_left _ hbest_le
            _ = b ^ (1 + greedyBranchCount best) := by rw [Nat.pow_add, Nat.pow_one]
        · simp only [hbp, ↓reduceIte, Nat.zero_add]
          have hcs_eq := hspec.1
          have hmax := hspec.2
          rw [hcs_eq] at hbp hmax ⊢
          have hzeros := siblings_zero_of_not_branch hmax hbp
          simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons,
            hzeros.1, hzeros.2, Nat.zero_add, Nat.add_zero]
          exact hbest_le

/-- **Ogden's Branch-Point Spine Lemma (`ogden68_branch_path_bound`):** If a marked parse tree has
branching factor at most `b` (`2 ≤ b`) and at least `b ^ k` distinguished leaves, then its greedy
root-to-leaf spine contains at least `k` branch points. -/
theorem ogden68_branch_path_bound {N T : Type} {b k : ℕ} (hb : 2 ≤ b)
    {mt : RawTree N (T × Bool)} (hbr : mt.maxBranching ≤ b) (hm : b ^ k ≤ markedCount mt) :
    k ≤ greedyBranchCount mt := by
  have hle : b ^ k ≤ b ^ greedyBranchCount mt :=
    le_trans hm (markedCount_le_pow_greedyBranchCount mt hbr)
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < b)).mp hle

/-- Binary / CNF specialization of Ogden's branch-point spine lemma (`b = 2`). -/
theorem ogden68_branch_path_bound_binary {N T : Type} {k : ℕ}
    {mt : RawTree N (T × Bool)} (hbr : mt.maxBranching ≤ 2) (hm : 2 ^ k ≤ markedCount mt) :
    k ≤ greedyBranchCount mt :=
  ogden68_branch_path_bound (le_refl 2) hbr hm

/-! ## Section 5: Branch-Point Spine Decomposition for Ogden's Lemma -/

/-- Composes a list of `(nonterminal, context)` branch segments into a single `RawCtx`. -/
def composeSegCtx {N T : Type} : List (N × RawCtx N (T × Bool)) → RawCtx N (T × Bool)
  | [] => .hole
  | (_, c) :: rest => c.comp (composeSegCtx rest)

/-- Plugs a tail subtree through a list of branch segments. -/
def plugSegs {N T : Type} (segs : List (N × RawCtx N (T × Bool)))
    (tail : RawTree N (T × Bool)) : RawTree N (T × Bool) :=
  (composeSegCtx segs).plug tail

/-- `plugSegs` on `cons` unfolds to plugging into the head segment. -/
@[simp] theorem plugSegs_cons {N T : Type} (A : N) (c : RawCtx N (T × Bool))
    (rest : List (N × RawCtx N (T × Bool))) (tail : RawTree N (T × Bool)) :
    plugSegs ((A, c) :: rest) tail = c.plug (plugSegs rest tail) := by
  simp [plugSegs, composeSegCtx]

/-- `plugSegs` splits cleanly across `List.append`. -/
theorem plugSegs_append {N T : Type} (s₁ s₂ : List (N × RawCtx N (T × Bool)))
    (tail : RawTree N (T × Bool)) :
    plugSegs (s₁ ++ s₂) tail = (composeSegCtx s₁).plug (plugSegs s₂ tail) := by
  induction s₁ with
  | nil => simp [plugSegs, composeSegCtx, RawCtx.plug]
  | cons hd tl ih =>
      rcases hd with ⟨A, c⟩
      simp only [List.cons_append, plugSegs_cons, composeSegCtx, RawCtx.plug_comp]
      rw [ih]

/-- Composition of `composeSegCtx` over `List.append`. -/
theorem composeSegCtx_append {N T : Type} (s₁ s₂ : List (N × RawCtx N (T × Bool))) :
    composeSegCtx (s₁ ++ s₂) = (composeSegCtx s₁).comp (composeSegCtx s₂) := by
  induction s₁ with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨A, c⟩
      simp only [List.cons_append, composeSegCtx, ih]
      exact (RawCtx.comp_assoc c (composeSegCtx tl) (composeSegCtx s₂)).symm

/-- Extracted greedy branch-point spine of a marked tree: a top non-branching context, a list of
branch-point segments `(A, seg)`, and a marked tail leaf. -/
structure BranchSpine (N T : Type) where
  -- Non-branching context from root to the first branch point (or to the leaf).
  topCtx : RawCtx N (T × Bool)
  -- Branch-point segments in top-down order; each `(A, seg)` starts at a branch point `A`.
  segs : List (N × RawCtx N (T × Bool))
  -- Marked leaf at the bottom of the greedy spine.
  tail : RawTree N (T × Bool)

/-- Recursively extracts the greedy branch-point spine of a marked tree `mt`. -/
def extractBranchSpine {N T : Type} : RawTree N (T × Bool) → BranchSpine N T
  | .leaf p => ⟨.hole, [], .leaf p⟩
  | .node A cs =>
      match hsplit : splitMaxMarked cs with
      | none => ⟨.hole, [], .node A cs⟩
      | some (l, best, r) =>
          have hmem : best ∈ cs := by
            rw [(splitMaxMarked_spec cs).2 l best r hsplit |>.1]
            simp
          have _ : sizeOf best < sizeOf (RawTree.node A cs) := sizeOf_lt_node hmem
          let sp := extractBranchSpine best
          let stepCtx := RawCtx.step A l sp.topCtx r
          if 2 ≤ (cs.filter (fun c => decide (0 < markedCount c))).length then
            ⟨.hole, (A, stepCtx) :: sp.segs, sp.tail⟩
          else
            ⟨stepCtx, sp.segs, sp.tail⟩
termination_by mt => sizeOf mt

/-- Unfolding lemma for `extractBranchSpine` on a leaf. -/
theorem extractBranchSpine_leaf {N T : Type} (p : T × Bool) :
    extractBranchSpine (N := N) (.leaf p) = ⟨.hole, [], .leaf p⟩ := by
  rw [extractBranchSpine]

/-- Unfolding lemma for `extractBranchSpine` on a node with a nonempty split. -/
theorem extractBranchSpine_node_some {N T : Type} (A : N) (cs : List (RawTree N (T × Bool)))
    {l r : List (RawTree N (T × Bool))} {best : RawTree N (T × Bool)}
    (h : splitMaxMarked cs = some (l, best, r)) :
    extractBranchSpine (.node A cs) =
      let sp := extractBranchSpine best
      let stepCtx := RawCtx.step A l sp.topCtx r
      if 2 ≤ (cs.filter (fun c => decide (0 < markedCount c))).length then
        ⟨.hole, (A, stepCtx) :: sp.segs, sp.tail⟩
      else
        ⟨stepCtx, sp.segs, sp.tail⟩ := by
  rw [extractBranchSpine]
  split
  · rename_i h'
    rw [h] at h'
    cases h'
  · rename_i l' best' r' h'
    rw [h] at h'
    cases h'
    rfl

/-- Complete invariant bundle for `extractBranchSpine`: exact reconstruction, segment count,
branch-point nonterminal roots and positive sibling marks, positive tail mark, and suffix
exponential mark bounds. -/
theorem extractBranchSpine_spec {N T : Type} {b : ℕ}
    (mt : RawTree N (T × Bool)) (hbr : mt.maxBranching ≤ b) (hpos : 0 < markedCount mt) :
    let sp := extractBranchSpine mt
    sp.topCtx.plug (plugSegs sp.segs sp.tail) = mt ∧
    sp.segs.length = greedyBranchCount mt ∧
    0 < markedCount sp.tail ∧
    ctxMarkedCount sp.topCtx = 0 ∧
    (∀ seg ∈ sp.segs, (∀ s, seg.2.rootSym s = .nt seg.1) ∧ 0 < ctxMarkedCount seg.2) ∧
    (∀ j ≤ sp.segs.length,
      markedCount (plugSegs (sp.segs.drop j) sp.tail) ≤ b ^ (sp.segs.length - j)) := by
  refine RawTree.ind
    (P := fun mt => mt.maxBranching ≤ b → 0 < markedCount mt →
      let sp := extractBranchSpine mt
      sp.topCtx.plug (plugSegs sp.segs sp.tail) = mt ∧
      sp.segs.length = greedyBranchCount mt ∧
      0 < markedCount sp.tail ∧
      ctxMarkedCount sp.topCtx = 0 ∧
      (∀ seg ∈ sp.segs, (∀ s, seg.2.rootSym s = .nt seg.1) ∧ 0 < ctxMarkedCount seg.2) ∧
      (∀ j ≤ sp.segs.length,
        markedCount (plugSegs (sp.segs.drop j) sp.tail) ≤ b ^ (sp.segs.length - j)))
    ?_ ?_ mt hbr hpos
  · rintro ⟨a, flag⟩ _ hpos
    cases flag with
    | false => simp [markedCount] at hpos
    | true =>
        simp only [extractBranchSpine_leaf]
        refine ⟨rfl, ?_, ?_, ?_, (fun _ h => by cases h), ?_⟩
        · simp [greedyBranchCount]
        · simp [markedCount]
        · simp [ctxMarkedCount, RawCtx.leftYield, RawCtx.rightYield]
        · intro j hj
          have hj0 : j = 0 := by simp at hj; omega
          subst hj0
          simp [plugSegs, composeSegCtx, RawCtx.plug, markedCount]
  · intro A cs ih hbr hpos
    have hne : cs ≠ [] := by
      intro hnil
      subst hnil
      simp [markedCount] at hpos
    rcases splitMaxMarked_isSome hne with ⟨l, best, r, hsplit⟩
    have hspec := (splitMaxMarked_spec cs).2 l best r hsplit
    have hmem : best ∈ cs := by rw [hspec.1]; simp
    have hbest_br : best.maxBranching ≤ b := by
      simp only [RawTree.maxBranching, Nat.max_le, foldr_max_le_iff] at hbr
      exact hbr.2 best.maxBranching (List.mem_map_of_mem hmem)
    have hbest_pos : 0 < markedCount best := by
      by_contra h0
      have hbz : markedCount best = 0 := by omega
      have hsum0 : (cs.map markedCount).sum = 0 := by
        apply list_sum_eq_zero_of_all
        intro x hx
        rcases List.mem_map.mp hx with ⟨c, hc, rfl⟩
        have := hspec.2 c hc; omega
      simp [markedCount, hsum0] at hpos
    rcases ih best hmem hbest_br hbest_pos with ⟨hrecon, hlen, htail, htop0, hsegs, hsuff⟩
    have hstep_plug : ∀ t,
        (RawCtx.step A l (extractBranchSpine best).topCtx r).plug t =
        RawTree.node A (l ++ (extractBranchSpine best).topCtx.plug t :: r) := fun _ => rfl
    have hstep_ctxMarked :
        ctxMarkedCount (RawCtx.step A l (extractBranchSpine best).topCtx r) =
        (l.map markedCount).sum + (r.map markedCount).sum +
        ctxMarkedCount (extractBranchSpine best).topCtx := by
      simp only [ctxMarkedCount, RawCtx.leftYield, RawCtx.rightYield, List.map_append,
        List.count_append]
      have hsum_flat : ∀ xs : List (RawTree N (T × Bool)),
          (((xs.map RawTree.yield).flatten).map Prod.snd).count true =
          (xs.map markedCount).sum := by
        intro xs
        induction xs with
        | nil => simp
        | cons x rest ihr =>
            simp only [List.map_cons, List.flatten_cons, List.map_append, List.count_append,
              List.sum_cons, markedCount_eq_yield_count, ihr]
      rw [hsum_flat l, hsum_flat r]
      omega
    rw [extractBranchSpine_node_some A cs hsplit, greedyBranchCount_node_some A cs hsplit]
    dsimp only
    by_cases hbp : 2 ≤ (cs.filter (fun c => decide (0 < markedCount c))).length
    · simp only [hbp, ↓reduceIte]
      refine ⟨?_, ?_, htail, ?_, ?_, ?_⟩
      · simp only [RawCtx.plug, plugSegs_cons, hrecon, hspec.1]
      · simp [hlen, Nat.add_comm]
      · simp [ctxMarkedCount, RawCtx.leftYield, RawCtx.rightYield]
      · intro seg hseg
        rcases List.mem_cons.mp hseg with rfl | hrest
        · refine ⟨fun _ => rfl, ?_⟩
          rw [hstep_ctxMarked, htop0, Nat.add_zero]
          rw [hspec.1] at hbp
          exact exists_sibling_marked_of_branch hbp
        · exact hsegs seg hrest
      · intro j hj
        cases j with
        | zero =>
            simp only [List.drop_zero, List.length_cons, Nat.sub_zero, plugSegs_cons,
              hstep_plug, hrecon]
            rw [← hspec.1]
            have hbound := markedCount_le_pow_greedyBranchCount (.node A cs) hbr
            rw [greedyBranchCount_node_some A cs hsplit] at hbound
            simp only [hbp, ↓reduceIte] at hbound
            rw [← hlen, Nat.add_comm] at hbound
            exact hbound
        | succ k =>
            simp only [List.drop_succ_cons, List.length_cons, Nat.succ_sub_succ_eq_sub]
            exact hsuff k (by simp at hj; omega)
    · simp only [hbp, ↓reduceIte, Nat.zero_add]
      refine ⟨?_, hlen, htail, ?_, hsegs, hsuff⟩
      · simp only [hstep_plug, hrecon, hspec.1]
      · rw [hstep_ctxMarked, htop0, Nat.add_zero]
        have hcs_eq := hspec.1
        have hmax := hspec.2
        rw [hcs_eq] at hbp hmax
        have hzeros := siblings_zero_of_not_branch hmax hbp
        omega

end PNP.Ogden68
