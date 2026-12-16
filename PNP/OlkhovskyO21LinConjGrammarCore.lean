/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Linear Conjunctive Grammars, `LL(k)` Tables, and Normalization Cores (`PNP.OlkhovskyO21LinConjGrammarCore`)

This module formalizes the foundational definitions, uniqueness lemmas, and grammar
transformations for Ilya Olkhovsky and Alexander Okhotin, *On LL(k) linear conjunctive grammars*
(`arXiv:2112.08014v1`, Dec 2021), strictly without Mathlib dependencies:

1. **Linear Conjunctive Grammars & Parse Trees (Section 2):**
   - `Conjunct`, `LCGRHS`, `LCGRule`, `LCGGrammar`, `LCGParseTree`, `LCGTreeList`,
     `ValidTree`, `LCGDerives`, and exact yield/derivation equivalence (`lcgDerives_iff_exists_tree`).
   - Subtree occurrences (`SubtreeOcc`), `k`-symbol lookahead (`firstK`), predictive `LL(k)` tables
     (`LLTable`, `IsLLk`), monotonicity (`IsLLk.mono`, lifting `LL(0)` cleanly to `LL(1)`),
     aligned normal form (`IsAligned`, `IsAlignedLL1`), left-recursive rules (`IsLeftRecRHS`,
     `NoLeftRec`), and short rules (`NoShortRules`).
2. **Subtree Uniqueness & Left-Recursion Elimination (Section 3, Lemmas 1–2):**
   - `lcg_subtree_unique` (**Lemma 1**): identical left-leaf prefixes determine identical
     `A`-subtrees in any `LL(k)` linear conjunctive grammar.
   - `olkhovsky21_elim_left_rec` (**Lemma 2**, Claims 1–6): finite left-chain expansion
     (`leftExpandAux` / `leftExpandTree`) eliminates all left-recursive rules while preserving
     the language and `LL(k)` predictability.
3. **Canonical Finite-Nonterminal Prefix Alignment (Section 3, Lemma 3):**
   - `SplitNT`, `splitPrefixGrammar`, `splitPrefixTable`, and `olkhovsky21_to_aligned`:
     splits every multi-symbol left prefix `a u B v` canonically via finite suffix nonterminals
     `(u, B, v)` (after dropping unreachable mismatched-head rules), producing an equivalent
     aligned `LL(k)` grammar.
4. **Lookahead Suffix Push (`Lemma 4`) and Left-Buffer `LL(1)` Reduction (`Lemma 5`) Constructions:**
   - `shiftLookaheadGrammar` and `shiftLookaheadTable` using `First_{k-1}` (`k ≥ 1`) to eliminate
     short rules.
   - `derivesAligned` (computable membership decider on aligned grammars) and `bufferLL1Grammar` /
     `bufferLL1Table` (`k ≥ 2`) implementing the `(k - 1)`-symbol left lookahead buffer for
     reducing `LL(k)` to `LL(1)` (and hence `LL(k - 1)`).

## References

- I. Olkhovsky and A. Okhotin, *On LL(k) linear conjunctive grammars*,
  `arXiv:2112.08014v1 [cs.FL]`, December 2021.
-/

namespace PNP.OlkhovskyO21LinConjGrammarCore

/-! ## Section 1: Elementary Finite-List and String Utilities -/

/-- The first `k` symbols of a word `w` (`First_k(w)` in Olkhovsky–Okhotin). -/
def firstK {α : Type} (k : Nat) (w : List α) : List α :=
  w.take k

/-- `firstK k w` has length at most `k`. -/
theorem firstK_length_le {α : Type} (k : Nat) (w : List α) : (firstK k w).length ≤ k := by
  simp only [firstK, List.length_take]
  exact Nat.min_le_left _ _

/-- Taking `k₁ ≤ k₂` symbols from `firstK k₂ w` equals `firstK k₁ w`. -/
theorem firstK_take_of_le {α : Type} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (w : List α) :
    firstK k₁ (firstK k₂ w) = firstK k₁ w := by
  simp only [firstK, List.take_take, Nat.min_eq_left hle]

/-- When `u.length = m`, `firstK (m + 1) (u ++ w) = u ++ firstK 1 w`. -/
theorem firstK_succ_append_eq {α : Type} {m : Nat} {u w : List α} (hu : u.length = m) :
    firstK (m + 1) (u ++ w) = u ++ firstK 1 w := by
  simp only [firstK, List.take_append, hu]
  have h1 : m + 1 - m = 1 := by omega
  have h2 : u.take (m + 1) = u := List.take_of_length_le (by omega)
  rw [h1, h2]

/-- Deduplicate a list while preserving membership. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
      let rest := dedupList xs
      if x ∈ rest then rest else x :: rest

/-- Membership in `dedupList xs` coincides with membership in `xs`. -/
theorem mem_dedupList {α : Type} [DecidableEq α] {x : α} {xs : List α} :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedupList]
  | cons a xs ih =>
      simp only [dedupList]
      by_cases h : a ∈ dedupList xs
      · simp only [h, ↓reduceIte, ih, List.mem_cons]
        constructor
        · intro hx; exact Or.inr hx
        · rintro (rfl | hx)
          · exact ih.mp h
          · exact hx
      · simp only [h, ↓reduceIte, List.mem_cons, ih]

/-- `dedupList xs` contains no duplicate elements. -/
theorem nodup_dedupList {α : Type} [DecidableEq α] (xs : List α) : (dedupList xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a xs ih =>
      simp only [dedupList]
      by_cases h : a ∈ dedupList xs
      · simp only [h, ↓reduceIte]; exact ih
      · simp only [h, ↓reduceIte]; exact List.nodup_cons.mpr ⟨h, ih⟩

/-- Erase the first occurrence of `x` from `xs`. -/
def eraseFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | a :: xs => if a = x then xs else a :: eraseFirst x xs

/-- Length of `eraseFirst x xs` drops by `1` when `x ∈ xs`. -/
theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hx : x ∈ xs) : (eraseFirst x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
      simp only [eraseFirst]
      by_cases hax : a = x
      · simp [hax]
      · simp only [hax, ↓reduceIte, List.length_cons]
        have hx' : x ∈ xs := by
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact absurd rfl hax
          · exact hmem
        have := ih hx'
        omega

/-- Any element `y ≠ x` in `xs` remains in `eraseFirst x xs`. -/
theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {x y : α} {xs : List α}
    (hy : y ∈ xs) (hne : y ≠ x) : y ∈ eraseFirst x xs := by
  induction xs with
  | nil => cases hy
  | cons a xs ih =>
      simp only [eraseFirst]
      by_cases hax : a = x
      · simp only [hax, ↓reduceIte]
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact absurd hax hne
        · exact hmem
      · simp only [hax, ↓reduceIte, List.mem_cons]
        rcases List.mem_cons.mp hy with rfl | hmem
        · exact Or.inl rfl
        · exact Or.inr (ih hmem)

/-- Constructive pigeonhole inequality for lists: a duplicate-free sublist cannot exceed
    the length of a containing list. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {l₁ l₂ : List α}
    (hnd : l₁.Nodup) (hsub : ∀ x ∈ l₁, x ∈ l₂) : l₁.length ≤ l₂.length := by
  induction l₁ generalizing l₂ with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hna, hnd'⟩
      have ha : a ∈ l₂ := hsub a (List.mem_cons_self ..)
      have hlen := length_eraseFirst_of_mem ha
      have hsub' : ∀ y ∈ xs, y ∈ eraseFirst a l₂ := fun y hy => by
        have hne : y ≠ a := fun h => hna (h ▸ hy)
        exact mem_eraseFirst_of_ne (hsub y (List.mem_cons_of_mem a hy)) hne
      have hrec := ih hnd' hsub'
      simp only [List.length_cons]
      omega

/-- Enumerate all words of exact length `len` over `alphabet`. -/
def wordsOfLen {α : Type} (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | len + 1 =>
      (wordsOfLen alphabet len).flatMap fun w =>
        alphabet.map fun a => a :: w

/-- Membership characterization for `wordsOfLen`. -/
theorem mem_wordsOfLen {α : Type} {alphabet : List α} {len : Nat} {w : List α} :
    w ∈ wordsOfLen alphabet len ↔ w.length = len ∧ ∀ a ∈ w, a ∈ alphabet := by
  induction len generalizing w with
  | zero =>
      simp only [wordsOfLen, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero hlen
  | succ len ih =>
      simp only [wordsOfLen, List.mem_flatMap, List.mem_map]
      constructor
      · rintro ⟨u, hu, a, ha, rfl⟩
        rcases ih.mp hu with ⟨hlen, hall⟩
        refine ⟨by simp [hlen], fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hbu
        · exact ha
        · exact hall b hbu
      · rintro ⟨hlen, hall⟩
        cases w with
        | nil => simp at hlen
        | cons a u =>
            refine ⟨u, ih.mpr ⟨by simp at hlen; exact hlen, fun b hb => hall b (List.mem_cons_of_mem a hb)⟩,
              a, hall a (List.mem_cons_self ..), rfl⟩

/-- Enumerate all words of length at most `k` over `alphabet` (`Σ^{≤ k}`). -/
def wordsUpTo {α : Type} [DecidableEq α] (alphabet : List α) : Nat → List (List α)
  | 0 => [[]]
  | k + 1 => dedupList (wordsUpTo alphabet k ++ wordsOfLen alphabet (k + 1))

/-- Membership characterization for `wordsUpTo`. -/
theorem mem_wordsUpTo {α : Type} [DecidableEq α] {alphabet : List α} {k : Nat} {w : List α} :
    w ∈ wordsUpTo alphabet k ↔ w.length ≤ k ∧ ∀ a ∈ w, a ∈ alphabet := by
  induction k with
  | zero =>
      simp only [wordsUpTo, List.mem_singleton]
      constructor
      · rintro rfl; simp
      · rintro ⟨hlen, _⟩; exact List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
  | succ k ih =>
      simp only [wordsUpTo, mem_dedupList, List.mem_append, ih, mem_wordsOfLen]
      constructor
      · rintro (⟨hl, ha⟩ | ⟨hl, ha⟩) <;> exact ⟨by omega, ha⟩
      · rintro ⟨hl, ha⟩
        by_cases heq : w.length = k + 1
        · exact Or.inr ⟨heq, ha⟩
        · exact Or.inl ⟨by omega, ha⟩

/-- `wordsUpTo alphabet k` has no duplicate words. -/
theorem nodup_wordsUpTo {α : Type} [DecidableEq α] (alphabet : List α) (k : Nat) :
    (wordsUpTo alphabet k).Nodup := by
  cases k with
  | zero => simp [wordsUpTo]
  | succ k => exact nodup_dedupList _

/-- Strip a literal prefix `u` from `w`, returning `some x` iff `w = u ++ x`. -/
def stripPrefix {α : Type} [DecidableEq α] : List α → List α → Option (List α)
  | [], w => some w
  | a :: u, b :: w => if a = b then stripPrefix u w else none
  | _ :: _, [] => none

/-- Exact specification of `stripPrefix`. -/
theorem stripPrefix_eq_some_iff {α : Type} [DecidableEq α] {u w x : List α} :
    stripPrefix u w = some x ↔ w = u ++ x := by
  induction u generalizing w with
  | nil => simp [stripPrefix]
  | cons a u ih =>
      cases w with
      | nil => simp [stripPrefix]
      | cons b w =>
          simp only [stripPrefix, List.cons_append]
          by_cases hab : a = b
          · subst hab; simp [ih]
          · simp [hab, Ne.symm hab]

/-- Strip a literal suffix `v` from `w`, returning `some x` iff `w = x ++ v`. -/
def stripSuffix {α : Type} [DecidableEq α] (v w : List α) : Option (List α) :=
  (stripPrefix v.reverse w.reverse).map List.reverse

/-- Exact specification of `stripSuffix`. -/
theorem stripSuffix_eq_some_iff {α : Type} [DecidableEq α] {v w x : List α} :
    stripSuffix v w = some x ↔ w = x ++ v := by
  simp only [stripSuffix, Option.map_eq_some_iff, stripPrefix_eq_some_iff]
  constructor
  · rintro ⟨r, hrev, rfl⟩
    have := congrArg List.reverse hrev
    simpa [List.reverse_append] using this
  · rintro rfl
    exact ⟨x.reverse, by simp [List.reverse_append], by simp⟩

/-- Find the `0`-based index of an element `x` in `xs`, or `xs.length` if absent. -/
def idxOf {α : Type} [DecidableEq α] (x : α) : List α → Nat
  | [] => 0
  | a :: xs => if a = x then 0 else idxOf x xs + 1

/-- If `x ∈ xs`, then `idxOf x xs < xs.length` and `xs[idxOf x xs]? = some x`. -/
theorem idxOf_spec {α : Type} [DecidableEq α] {x : α} {xs : List α} (hx : x ∈ xs) :
    idxOf x xs < xs.length ∧ xs[idxOf x xs]? = some x := by
  induction xs with
  | nil => cases hx
  | cons a xs ih =>
      simp only [idxOf]
      by_cases hax : a = x
      · subst hax; simp
      · simp only [hax, ↓reduceIte, List.length_cons, List.getElem?_cons_succ]
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact absurd rfl hax
        · rcases ih hmem with ⟨hlt, hget⟩
          exact ⟨by omega, hget⟩

/-- On a duplicate-free list `xs`, `idxOf xs[q] xs = q` for every `q < xs.length`. -/
theorem idxOf_getElem_of_nodup {α : Type} [DecidableEq α] {xs : List α} (hnd : xs.Nodup)
    {q : Nat} (hq : q < xs.length) : idxOf xs[q] xs = q := by
  induction xs generalizing q with
  | nil => cases hq
  | cons a xs ih =>
      rcases List.nodup_cons.mp hnd with ⟨hna, hnd'⟩
      cases q with
      | zero => simp [idxOf]
      | succ q' =>
          have hq' : q' < xs.length := by simp only [List.length_cons] at hq; omega
          simp only [List.getElem_cons_succ, idxOf]
          have hne : a ≠ xs[q'] := fun h => hna (h ▸ List.getElem_mem hq')
          simp only [hne, ↓reduceIte]
          rw [ih hnd' hq']

/-- All nonempty proper suffixes of a word `u` (used to build canonical finite split nonterminals). -/
def properNonemptySuffixes {α : Type} : List α → List (List α)
  | [] => []
  | _ :: rest =>
      match rest with
      | [] => []
      | b :: tail => (b :: tail) :: properNonemptySuffixes (b :: tail)

/-- Membership characterization for `properNonemptySuffixes`. -/
theorem mem_properNonemptySuffixes {α : Type} {u s : List α} :
    s ∈ properNonemptySuffixes u ↔ s ≠ [] ∧ ∃ p, p ≠ [] ∧ p ++ s = u := by
  induction u with
  | nil =>
      simp only [properNonemptySuffixes, List.not_mem_nil, false_iff, not_and, not_exists]
      intro _ p hp heq
      cases p with
      | nil => exact hp rfl
      | cons _ _ => simp at heq
  | cons a rest ih =>
      cases rest with
      | nil =>
          simp only [properNonemptySuffixes, List.not_mem_nil, false_iff, not_and, not_exists]
          intro hs p hp heq
          cases p with
          | nil => exact hp rfl
          | cons _ p' =>
              cases p' with
              | nil =>
                  simp only [List.singleton_append, List.cons.injEq] at heq
                  exact hs heq.2
              | cons _ _ => simp at heq
      | cons b tail =>
          simp only [properNonemptySuffixes, List.mem_cons, ih]
          constructor
          · rintro (rfl | ⟨hs, p, hp, heq⟩)
            · exact ⟨List.cons_ne_nil b tail, [a], List.cons_ne_nil a [], rfl⟩
            · exact ⟨hs, a :: p, List.cons_ne_nil a p, by simp [heq]⟩
          · rintro ⟨hs, p, hp, heq⟩
            cases p with
            | nil => exact absurd rfl hp
            | cons x p' =>
                simp only [List.cons_append, List.cons.injEq] at heq
                cases p' with
                | nil =>
                    simp only [List.nil_append] at heq
                    exact Or.inl heq.2
                | cons y p'' =>
                    exact Or.inr ⟨hs, y :: p'', List.cons_ne_nil y p'', heq.2⟩

/-- Left cancellation of list concatenation: `l ++ a = l ++ b → a = b`. -/
theorem append_cancel_left {α : Type} {l a b : List α} (h : l ++ a = l ++ b) : a = b :=
  List.append_cancel_left h

/-- Right cancellation of list concatenation: `a ++ r = b ++ r → a = b`. -/
theorem append_cancel_right {α : Type} {a b r : List α} (h : a ++ r = b ++ r) : a = b :=
  List.append_cancel_right h

/-! ## Section 2: Linear Conjunctive Grammars, Parse Trees, and `LL(k)` Predictability -/

/-- A single linear conjunct `u B v` occurring inside a nonterminal rule of a linear conjunctive
    grammar (`Definition 1`). -/
structure Conjunct (Sym N : Type) where
  left : List Sym
  nt : N
  right : List Sym
  deriving DecidableEq, Repr

/-- The right-hand side of a rule in a linear conjunctive grammar: either a terminal string `y`
    or a conjunction `u_1 B_1 v_1 & ... & u_m B_m v_m` (`m ≥ 1`). -/
inductive LCGRHS (Sym N : Type) : Type where
  | term (y : List Sym) : LCGRHS Sym N
  | conj (cs : List (Conjunct Sym N)) : LCGRHS Sym N
  deriving DecidableEq, Repr

/-- A production rule `A → rhs` of a linear conjunctive grammar. -/
structure LCGRule (Sym N : Type) where
  lhs : N
  rhs : LCGRHS Sym N
  deriving DecidableEq, Repr

/-- Well-formedness predicate for a rule against finite nonterminal and terminal alphabets:
    all nonterminals lie in `nonterms`, all terminals lie in `terminals`, and every conjunction
    has at least one conjunct (`m ≥ 1`). -/
def RuleWF {Sym N : Type} (nonterms : List N) (terminals : List Sym) (r : LCGRule Sym N) : Prop :=
  r.lhs ∈ nonterms ∧
  match r.rhs with
  | .term y => ∀ a ∈ y, a ∈ terminals
  | .conj cs =>
      cs ≠ [] ∧
      ∀ c ∈ cs, c.nt ∈ nonterms ∧ (∀ a ∈ c.left, a ∈ terminals) ∧ (∀ a ∈ c.right, a ∈ terminals)

/-- A finite linear conjunctive grammar `G = (Σ, N, R, S)` (`Definition 1`). -/
structure LCGGrammar (Sym N : Type) where
  terminals : List Sym
  terminals_nodup : terminals.Nodup
  nonterms : List N
  nonterms_nodup : nonterms.Nodup
  start : N
  start_mem : start ∈ nonterms
  rules : List (LCGRule Sym N)
  rules_wf : ∀ r ∈ rules, RuleWF nonterms terminals r

mutual
  /-- A parse tree (shared-leaf DAG representation) for a linear conjunctive grammar
      (`Definition 2`). -/
  inductive LCGParseTree (Sym N : Type) : Type where
    | term (lhs : N) (y : List Sym) : LCGParseTree Sym N
    | conj (lhs : N) (cs : List (Conjunct Sym N)) (w : List Sym)
        (children : LCGTreeList Sym N) : LCGParseTree Sym N

  /-- Ordered list of child parse trees matching the conjuncts of a nonterminal rule. -/
  inductive LCGTreeList (Sym N : Type) : Type where
    | nil : LCGTreeList Sym N
    | cons (head : LCGParseTree Sym N) (tail : LCGTreeList Sym N) : LCGTreeList Sym N
end

/-- Root nonterminal label of a parse tree. -/
def LCGParseTree.root {Sym N : Type} : LCGParseTree Sym N → N
  | .term A _ => A
  | .conj A _ _ _ => A

/-- Yield string defined by a parse tree. -/
def LCGParseTree.yield {Sym N : Type} : LCGParseTree Sym N → List Sym
  | .term _ y => y
  | .conj _ _ w _ => w

/-- Rule right-hand side applied at the root of a parse tree. -/
def LCGParseTree.rootRHS {Sym N : Type} : LCGParseTree Sym N → LCGRHS Sym N
  | .term _ y => .term y
  | .conj _ cs _ _ => .conj cs

mutual
  /-- Height of a parse tree (`0` for a single terminal rule). -/
  def LCGParseTree.height {Sym N : Type} : LCGParseTree Sym N → Nat
    | .term _ _ => 0
    | .conj _ _ _ ch => ch.maxHeight + 1

  /-- Maximum height among a list of child parse trees. -/
  def LCGTreeList.maxHeight {Sym N : Type} : LCGTreeList Sym N → Nat
    | .nil => 0
    | .cons t ts => Nat.max t.height ts.maxHeight
end

mutual
  /-- Validity of a parse tree with respect to grammar `G` (`Definition 2`). -/
  def ValidTree {Sym N : Type} (G : LCGGrammar Sym N) : LCGParseTree Sym N → Prop
    | .term A y => ⟨A, .term y⟩ ∈ G.rules
    | .conj A cs w ch =>
        ⟨A, .conj cs⟩ ∈ G.rules ∧ cs ≠ [] ∧ ValidChildren G cs w ch

  /-- Validity of a list of child parse trees against conjunct list `cs` and shared yield `w`. -/
  def ValidChildren {Sym N : Type} (G : LCGGrammar Sym N) :
      List (Conjunct Sym N) → List Sym → LCGTreeList Sym N → Prop
    | [], _, .nil => True
    | c :: cs, w, .cons t ts =>
        ValidTree G t ∧ t.root = c.nt ∧ c.left ++ t.yield ++ c.right = w ∧
        ValidChildren G cs w ts
    | _, _, _ => False
end

/-- Every symbol occurring in the yield of a valid parse tree belongs to `G.terminals`. -/
theorem validTree_yield_mem_terminals {Sym N : Type} {G : LCGGrammar Sym N} {t : LCGParseTree Sym N}
    (hv : ValidTree G t) : ∀ a ∈ t.yield, a ∈ G.terminals := by
  have aux : ∀ n (t : LCGParseTree Sym N), t.height ≤ n → ValidTree G t →
      ∀ a ∈ t.yield, a ∈ G.terminals := by
    intro n
    induction n with
    | zero =>
        intro t hle hv
        cases t with
        | term A y => exact (G.rules_wf _ hv).2
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro t hle hv
        cases t with
        | term A y => exact (G.rules_wf _ hv).2
        | conj A cs w ch =>
            rcases hv with ⟨hrule, hne, hch⟩
            have hwf := (G.rules_wf _ hrule).2
            cases cs with
            | nil => exact absurd rfl hne
            | cons c cs' =>
                cases ch with
                | nil => cases hch
                | cons t0 ts0 =>
                    rcases hch with ⟨ht0, _, hsplit, _⟩
                    have hcwf := hwf.2 c (List.mem_cons_self ..)
                    have ht0_h : t0.height ≤ n := by
                      simp only [LCGParseTree.height, LCGTreeList.maxHeight] at hle
                      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)
                    have iht := ih t0 ht0_h ht0
                    intro a ha
                    rw [show (LCGParseTree.conj A (c :: cs') w (.cons t0 ts0)).yield = w from rfl,
                      ← hsplit] at ha
                    simp only [List.mem_append] at ha
                    rcases ha with (hl | hm) | hr
                    · exact hcwf.2.1 a hl
                    · exact iht a hm
                    · exact hcwf.2.2 a hr
  exact aux t.height t (Nat.le_refl _) hv

/-- The root of any valid parse tree belongs to `G.nonterms`. -/
theorem validTree_root_mem_nonterms {Sym N : Type} {G : LCGGrammar Sym N} {t : LCGParseTree Sym N}
    (hv : ValidTree G t) : t.root ∈ G.nonterms := by
  cases t with
  | term A y => exact (G.rules_wf _ hv).1
  | conj A cs w ch => exact (G.rules_wf _ hv.1).1

mutual
  /-- Inductive derivation relation `LCGDerives G A w` (`w ∈ L_G(A)`). -/
  inductive LCGDerives {Sym N : Type} (G : LCGGrammar Sym N) : N → List Sym → Prop where
    | term {A : N} {y : List Sym} (hrule : ⟨A, .term y⟩ ∈ G.rules) : LCGDerives G A y
    | conj {A : N} {cs : List (Conjunct Sym N)} {w : List Sym}
        (hrule : ⟨A, .conj cs⟩ ∈ G.rules) (hne : cs ≠ [])
        (hcs : LCGDerivesAll G cs w) :
        LCGDerives G A w

  /-- Conjunction derivation witness matching every conjunct in `cs` to yield `w`. -/
  inductive LCGDerivesAll {Sym N : Type} (G : LCGGrammar Sym N) :
      List (Conjunct Sym N) → List Sym → Prop where
    | nil (w : List Sym) : LCGDerivesAll G [] w
    | cons {c : Conjunct Sym N} {cs : List (Conjunct Sym N)} {y w : List Sym}
        (hsplit : c.left ++ y ++ c.right = w)
        (hd : LCGDerives G c.nt y)
        (hrest : LCGDerivesAll G cs w) :
        LCGDerivesAll G (c :: cs) w
end

/-- Characterization of `LCGDerivesAll` as a pointwise derivation condition on every conjunct. -/
theorem lcgDerivesAll_iff {Sym N : Type} {G : LCGGrammar Sym N}
    {cs : List (Conjunct Sym N)} {w : List Sym} :
    LCGDerivesAll G cs w ↔ ∀ c ∈ cs, ∃ y, c.left ++ y ++ c.right = w ∧ LCGDerives G c.nt y := by
  constructor
  · intro hall
    induction cs with
    | nil => intro c hc; cases hc
    | cons c0 cs ih =>
        cases hall with
        | cons hsplit hd hrest =>
            intro c hc
            rcases List.mem_cons.mp hc with rfl | hmem
            · exact ⟨_, hsplit, hd⟩
            · exact ih hrest c hmem
  · intro hall
    induction cs with
    | nil => exact .nil w
    | cons c cs ih =>
        rcases hall c (List.mem_cons_self ..) with ⟨y, hsplit, hd⟩
        exact .cons hsplit hd (ih fun c' hc' => hall c' (List.mem_cons_of_mem c hc'))

/-- Helper converting a universal conjunct derivation witness into a valid `LCGTreeList`. -/
private theorem validChildren_of_all {Sym N : Type} {G : LCGGrammar Sym N}
    {cs : List (Conjunct Sym N)} {w : List Sym}
    (h : ∀ c ∈ cs, ∃ t, ValidTree G t ∧ t.root = c.nt ∧ c.left ++ t.yield ++ c.right = w) :
    ∃ ch, ValidChildren G cs w ch := by
  induction cs with
  | nil => exact ⟨.nil, trivial⟩
  | cons c cs ih =>
      rcases h c (List.mem_cons_self ..) with ⟨t, ht, hroot, hsplit⟩
      rcases ih (fun c' hc' => h c' (List.mem_cons_of_mem c hc')) with ⟨ts, hts⟩
      exact ⟨.cons t ts, ht, hroot, hsplit, hts⟩

/-- Helper extracting `LCGDerivesAll` from `ValidChildren`. -/
private theorem derivesAll_of_validChildren {Sym N : Type} {G : LCGGrammar Sym N}
    {cs : List (Conjunct Sym N)} {w : List Sym} {ch : LCGTreeList Sym N}
    (hch : ValidChildren G cs w ch)
    (ih : ∀ t, ValidTree G t → t.height ≤ ch.maxHeight → LCGDerives G t.root t.yield) :
    LCGDerivesAll G cs w := by
  induction cs generalizing ch with
  | nil => exact .nil w
  | cons c0 cs ihcs =>
      cases ch with
      | nil => cases hch
      | cons t ts =>
          rcases hch with ⟨ht, hroot, hsplit, hts⟩
          have hd0 : LCGDerives G c0.nt t.yield := by
            rw [← hroot]
            exact ih t ht (Nat.le_max_left _ _)
          have hrest := ihcs hts (fun u hu hle =>
            ih u hu (Nat.le_trans hle (Nat.le_max_right _ _)))
          exact .cons hsplit hd0 hrest

/-- Helper converting `LCGDerives` and `LCGDerivesAll` simultaneously to valid parse trees. -/
private theorem exists_tree_of_lcgDerives {Sym N : Type} {G : LCGGrammar Sym N} :
    (∀ {A : N} {w : List Sym}, LCGDerives G A w →
      ∃ t, ValidTree G t ∧ t.root = A ∧ t.yield = w) ∧
    (∀ {cs : List (Conjunct Sym N)} {w : List Sym}, LCGDerivesAll G cs w →
      ∃ ch, ValidChildren G cs w ch) := by
  refine ⟨?_, ?_⟩
  · intro A w hd
    exact @LCGDerives.rec Sym N G
      (fun A w _ => ∃ t, ValidTree G t ∧ t.root = A ∧ t.yield = w)
      (fun cs w _ => ∃ ch, ValidChildren G cs w ch)
      (fun hrule => ⟨.term _ _, hrule, rfl, rfl⟩)
      (fun hrule hne _ ⟨ch, hch⟩ => ⟨.conj _ _ _ ch, ⟨hrule, hne, hch⟩, rfl, rfl⟩)
      (fun _ => ⟨.nil, trivial⟩)
      (fun hsplit _ _ ⟨t, ht, hr, hy⟩ ⟨ts, hts⟩ =>
        ⟨.cons t ts, ht, hr, hy.symm ▸ hsplit, hts⟩)
      A w hd
  · intro cs w hall
    exact @LCGDerivesAll.rec Sym N G
      (fun A w _ => ∃ t, ValidTree G t ∧ t.root = A ∧ t.yield = w)
      (fun cs w _ => ∃ ch, ValidChildren G cs w ch)
      (fun hrule => ⟨.term _ _, hrule, rfl, rfl⟩)
      (fun hrule hne _ ⟨ch, hch⟩ => ⟨.conj _ _ _ ch, ⟨hrule, hne, hch⟩, rfl, rfl⟩)
      (fun _ => ⟨.nil, trivial⟩)
      (fun hsplit _ _ ⟨t, ht, hr, hy⟩ ⟨ts, hts⟩ =>
        ⟨.cons t ts, ht, hr, hy.symm ▸ hsplit, hts⟩)
      cs w hall

/-- Exact equivalence between inductive derivation `LCGDerives` and valid parse-tree existence. -/
theorem lcgDerives_iff_exists_tree {Sym N : Type} {G : LCGGrammar Sym N} {A : N} {w : List Sym} :
    LCGDerives G A w ↔ ∃ t, ValidTree G t ∧ t.root = A ∧ t.yield = w := by
  constructor
  · exact exists_tree_of_lcgDerives.1
  · rintro ⟨t, hv, rfl, rfl⟩
    have aux : ∀ n t, t.height ≤ n → ValidTree G t → LCGDerives G t.root t.yield := by
      intro n
      induction n with
      | zero =>
          intro t hle hv
          cases t with
          | term A y => exact .term hv
          | conj _ _ _ _ => simp [LCGParseTree.height] at hle
      | succ n ih =>
          intro t hle hv
          cases t with
          | term A y => exact .term hv
          | conj A cs w ch =>
              rcases hv with ⟨hrule, hne, hch⟩
              simp only [LCGParseTree.height] at hle
              exact .conj hrule hne (derivesAll_of_validChildren hch
                (fun u hu huh => ih u (by omega) hu))
    exact aux t.height t (Nat.le_refl _) hv

/-- The language `L(G) = L_G(S)` defined by a linear conjunctive grammar (`Definition 2`). -/
def InLang {Sym N : Type} (G : LCGGrammar Sym N) (w : List Sym) : Prop :=
  LCGDerives G G.start w

/-- Pairing predicate stating that `(c, child)` occupies the same position in `(cs, ch)`. -/
inductive ChildPair {Sym N : Type} :
    List (Conjunct Sym N) → LCGTreeList Sym N → Conjunct Sym N → LCGParseTree Sym N → Prop where
  | head (c : Conjunct Sym N) (cs : List (Conjunct Sym N))
      (t : LCGParseTree Sym N) (ts : LCGTreeList Sym N) :
      ChildPair (c :: cs) (.cons t ts) c t
  | tail {c₀ c : Conjunct Sym N} {cs : List (Conjunct Sym N)}
      {t₀ t : LCGParseTree Sym N} {ts : LCGTreeList Sym N}
      (h : ChildPair cs ts c t) :
      ChildPair (c₀ :: cs) (.cons t₀ ts) c t

/-- A child paired by `ChildPair` has height strictly bounded by the parent's `maxHeight`. -/
theorem childPair_height_le {Sym N : Type} {cs : List (Conjunct Sym N)} {ch : LCGTreeList Sym N}
    {c : Conjunct Sym N} {t : LCGParseTree Sym N} (hp : ChildPair cs ch c t) :
    t.height ≤ ch.maxHeight := by
  induction hp with
  | head _ _ _ _ => exact Nat.le_max_left _ _
  | tail _ ih =>
      simp only [LCGTreeList.maxHeight]
      exact Nat.le_trans ih (Nat.le_max_right _ _)

/-- A `ChildPair` inside `ValidChildren` inherits validity, root label, and yield splitting. -/
theorem validChildren_childPair {Sym N : Type} {G : LCGGrammar Sym N}
    {cs : List (Conjunct Sym N)} {w : List Sym} {ch : LCGTreeList Sym N}
    {c : Conjunct Sym N} {t : LCGParseTree Sym N}
    (hch : ValidChildren G cs w ch) (hp : ChildPair cs ch c t) :
    ValidTree G t ∧ t.root = c.nt ∧ c.left ++ t.yield ++ c.right = w ∧ c ∈ cs := by
  induction hp with
  | head _ _ _ _ =>
      rcases hch with ⟨ht, hr, hs, _⟩
      exact ⟨ht, hr, hs, List.mem_cons_self ..⟩
  | tail _ ih =>
      rcases hch with ⟨_, _, _, hts⟩
      rcases ih hts with ⟨ht, hr, hs, hm⟩
      exact ⟨ht, hr, hs, List.mem_cons_of_mem _ hm⟩

/-- Every conjunct `c ∈ cs` in `ValidChildren G cs w ch` has a matching child tree in `ch`. -/
theorem exists_childPair_of_mem {Sym N : Type} {G : LCGGrammar Sym N}
    {cs : List (Conjunct Sym N)} {w : List Sym} {ch : LCGTreeList Sym N}
    (hch : ValidChildren G cs w ch) {c : Conjunct Sym N} (hc : c ∈ cs) :
    ∃ t, ChildPair cs ch c t := by
  induction cs generalizing ch with
  | nil => cases hc
  | cons c0 cs ih =>
      cases ch with
      | nil => cases hch
      | cons t0 ts0 =>
          rcases List.mem_cons.mp hc with rfl | hmem
          · exact ⟨t0, .head ..⟩
          · rcases ih hch.2.2.2 hmem with ⟨t, hp⟩
            exact ⟨t, .tail hp⟩

/-- `SubtreeOcc τ l r sub` asserts that `sub` occurs as a subtree of `τ` with leaves `l` to its
    left and leaves `r` to its right (`Definition 3`). -/
inductive SubtreeOcc {Sym N : Type} :
    LCGParseTree Sym N → List Sym → List Sym → LCGParseTree Sym N → Prop where
  | here (t : LCGParseTree Sym N) : SubtreeOcc t [] [] t
  | step {A : N} {cs : List (Conjunct Sym N)} {w : List Sym} {ch : LCGTreeList Sym N}
      {c : Conjunct Sym N} {child sub : LCGParseTree Sym N} {l r : List Sym}
      (hpair : ChildPair cs ch c child)
      (hsub : SubtreeOcc child l r sub) :
      SubtreeOcc (.conj A cs w ch) (c.left ++ l) (r ++ c.right) sub

/-- Transitivity of `SubtreeOcc`. -/
theorem SubtreeOcc.trans {Sym N : Type} {t mid sub : LCGParseTree Sym N} {l₁ r₁ l₂ r₂ : List Sym}
    (h₁ : SubtreeOcc t l₁ r₁ mid) (h₂ : SubtreeOcc mid l₂ r₂ sub) :
    SubtreeOcc t (l₁ ++ l₂) (r₂ ++ r₁) sub := by
  induction h₁ with
  | here _ => simpa using h₂
  | step hpair _ ih =>
      simpa [List.append_assoc] using SubtreeOcc.step hpair (ih h₂)

/-- Every subtree of a valid parse tree is valid, splits the parent's yield cleanly, and has
    height at most the parent's height. -/
theorem subtreeOcc_props {Sym N : Type} {G : LCGGrammar Sym N}
    {t sub : LCGParseTree Sym N} {l r : List Sym}
    (hv : ValidTree G t) (hocc : SubtreeOcc t l r sub) :
    ValidTree G sub ∧ l ++ sub.yield ++ r = t.yield ∧ sub.height ≤ t.height := by
  induction hocc with
  | here _ => exact ⟨hv, by simp, Nat.le_refl _⟩
  | @step A cs w ch c child sub_i l_i r_i hpair _ ih =>
      rcases hv with ⟨_, _, hch⟩
      rcases validChildren_childPair hch hpair with ⟨hcval, _, hcsplit, _⟩
      rcases ih hcval with ⟨hsubv, hsuby, hsubh⟩
      refine ⟨hsubv, ?_, ?_⟩
      · change (c.left ++ l_i) ++ sub_i.yield ++ (r_i ++ c.right) = w
        rw [← hcsplit, ← hsuby]
        simp [List.append_assoc]
      · simp only [LCGParseTree.height]
        have hchh := childPair_height_le hpair
        omega

/-- A predictive `LL(k)` parsing table `T : N × Σ^{≤ k} ⇀ R` (`Definition 4`). -/
abbrev LLTable (Sym N : Type) := N → List Sym → Option (LCGRHS Sym N)

/-- `IsLLk G tbl k` asserts that `tbl` is a valid `LL(k)` table for `G` (`Definition 4`):
    every returned right-hand side belongs to `G.rules`, and at every subtree `sub` of every
    parse tree of `G` (rooted at `G.start`), `tbl` predicts the exact rule applied at `sub`. -/
structure IsLLk {Sym N : Type} (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) : Prop where
  table_sound : ∀ A x rhs, tbl A x = some rhs → ⟨A, rhs⟩ ∈ G.rules
  predict : ∀ t l r sub,
    ValidTree G t → t.root = G.start → SubtreeOcc t l r sub →
    tbl sub.root (firstK k (sub.yield ++ r)) = some sub.rootRHS

/-- Monotonicity of `LL(k)`: any `LL(k)` grammar is also `LL(k')` for every `k' ≥ k`
    (in particular, every `LL(0)` grammar is cleanly `LL(1)`). -/
theorem isLLk_mono {Sym N : Type} {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k k' : Nat}
    (hll : IsLLk G tbl k) (hle : k ≤ k') :
    IsLLk G (fun A x => tbl A (firstK k x)) k' where
  table_sound A x rhs h := hll.table_sound A (firstK k x) rhs h
  predict t l r sub hv hroot hocc := by
    rw [firstK_take_of_le hle]
    exact hll.predict t l r sub hv hroot hocc

/-- A rule RHS is aligned (`Definition 5`) if it is terminal or every conjunct has a common
    single-symbol left prefix `[a]` and `cs ≠ []`. -/
def IsAlignedRHS {Sym N : Type} : LCGRHS Sym N → Prop
  | .term _ => True
  | .conj cs => cs ≠ [] ∧ ∃ a : Sym, ∀ c ∈ cs, c.left = [a]

/-- A grammar `G` is aligned (`Definition 5`) if every rule in `G.rules` is aligned. -/
def IsAligned {Sym N : Type} (G : LCGGrammar Sym N) : Prop :=
  ∀ r ∈ G.rules, IsAlignedRHS r.rhs

/-- Combined predicate for an aligned `LL(1)` linear conjunctive grammar with table `tbl`. -/
def IsAlignedLL1 {Sym N : Type} (G : LCGGrammar Sym N) (tbl : LLTable Sym N) : Prop :=
  IsAligned G ∧ IsLLk G tbl 1

/-- A rule RHS is left-recursive (`Definition 6`) if it is a conjunction having at least one
    conjunct with empty left prefix `c.left = []`. -/
def IsLeftRecRHS {Sym N : Type} : LCGRHS Sym N → Prop
  | .term _ => False
  | .conj cs => ∃ c ∈ cs, c.left = []

/-- A grammar has no left-recursive rules (`Lemma 2`). -/
def NoLeftRec {Sym N : Type} (G : LCGGrammar Sym N) : Prop :=
  ∀ r ∈ G.rules, ¬ IsLeftRecRHS r.rhs

/-- A grammar has no short rules for lookahead `k` (`Definition 8`): no terminal rule `A → y`
    with `|y| < k - 1` occurs at a subtree followed by a nonempty string `r ≠ []`. -/
def NoShortRules {Sym N : Type} (G : LCGGrammar Sym N) (k : Nat) : Prop :=
  ∀ t l r A y,
    ValidTree G t → t.root = G.start → SubtreeOcc t l r (.term A y) →
    r ≠ [] → k - 1 ≤ y.length

/-- In an aligned grammar without short rules, EVERY subtree (not just terminal leaves) followed
    by a nonempty string `r ≠ []` has yield length at least `k - 1`. -/
theorem noShortRules_subtree_length {Sym N : Type} {G : LCGGrammar Sym N} {k : Nat}
    (hns : NoShortRules G k) {t sub : LCGParseTree Sym N} {l r : List Sym}
    (hv : ValidTree G t) (hroot : t.root = G.start) (hocc : SubtreeOcc t l r sub)
    (hr : r ≠ []) : k - 1 ≤ sub.yield.length := by
  have aux : ∀ n (l r : List Sym) (sub : LCGParseTree Sym N),
      sub.height ≤ n → SubtreeOcc t l r sub → r ≠ [] → k - 1 ≤ sub.yield.length := by
    intro n
    induction n with
    | zero =>
        intro l r sub hle hocc hr
        cases sub with
        | term A y => exact hns t l r A y hv hroot hocc hr
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro l r sub hle hocc hr
        cases sub with
        | term A y => exact hns t l r A y hv hroot hocc hr
        | conj A cs w ch =>
            rcases (subtreeOcc_props hv hocc).1 with ⟨_, hne, hch⟩
            cases cs with
            | nil => exact absurd rfl hne
            | cons c cs' =>
                cases ch with
                | nil => cases hch
                | cons child ts =>
                    rcases hch with ⟨_, _, hsplit, _⟩
                    have hocc' : SubtreeOcc t (l ++ c.left) (c.right ++ r) child := by
                      simpa using hocc.trans (.step (.head c cs' child ts) (.here child))
                    have hr' : c.right ++ r ≠ [] := fun h => hr (List.append_eq_nil_iff.mp h).2
                    have hch_h : child.height ≤ n := by
                      simp only [LCGParseTree.height, LCGTreeList.maxHeight] at hle
                      exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)
                    have hrec := ih (l ++ c.left) (c.right ++ r) child hch_h hocc' hr'
                    change k - 1 ≤ w.length
                    rw [← hsplit, List.length_append, List.length_append]
                    omega
  exact aux sub.height l r sub (Nat.le_refl _) hocc hr

/-! ## Section 3: Lemma 1 (Subtree Uniqueness in `LL(k)` Linear Conjunctive Grammars) -/

/-- Helper proving child-list equality for Lemma 1 by simultaneous induction on `(cs, ch₁, ch₂)`. -/
private theorem lcg_children_unique {Sym N : Type} {G : LCGGrammar Sym N}
    {cs : List (Conjunct Sym N)}
    {w₁ w₂ : List Sym} {ch₁ ch₂ : LCGTreeList Sym N}
    (hch₁ : ValidChildren G cs w₁ ch₁) (hch₂ : ValidChildren G cs w₂ ch₂)
    (hstep : ∀ c child₁ child₂,
      ChildPair cs ch₁ c child₁ → ChildPair cs ch₂ c child₂ →
      child₁ = child₂) :
    ch₁ = ch₂ := by
  induction cs generalizing ch₁ ch₂ with
  | nil =>
      cases ch₁ with
      | nil =>
          cases ch₂ with
          | nil => rfl
          | cons _ _ => cases hch₂
      | cons _ _ => cases hch₁
  | cons c cs ih =>
      cases ch₁ with
      | nil => cases hch₁
      | cons u₁ us₁ =>
          cases ch₂ with
          | nil => cases hch₂
          | cons u₂ us₂ =>
              have hu : u₁ = u₂ := hstep c u₁ u₂ (.head ..) (.head ..)
              have hus : us₁ = us₂ := ih hch₁.2.2.2 hch₂.2.2.2
                (fun c' v₁ v₂ hp₁ hp₂ => hstep c' v₁ v₂ (.tail hp₁) (.tail hp₂))
              rw [hu, hus]

/-- **Lemma 1 (Olkhovsky–Okhotin 2021):** In an `LL(k)` linear conjunctive grammar, any two
    `A`-subtrees occurring after the same left prefix `l` in parse trees of the same string `w`
    are identical (and in particular define the same substring and following suffix). -/
theorem lcg_subtree_unique {Sym N : Type} {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k : Nat}
    (hll : IsLLk G tbl k) {t₁ t₂ sub₁ sub₂ : LCGParseTree Sym N} {l r₁ r₂ : List Sym}
    (hv₁ : ValidTree G t₁) (hroot₁ : t₁.root = G.start)
    (hv₂ : ValidTree G t₂) (hroot₂ : t₂.root = G.start)
    (hyield : t₁.yield = t₂.yield)
    (hocc₁ : SubtreeOcc t₁ l r₁ sub₁) (hocc₂ : SubtreeOcc t₂ l r₂ sub₂)
    (hsubroot : sub₁.root = sub₂.root) :
    sub₁ = sub₂ := by
  have aux : ∀ n (l r₁ r₂ : List Sym) (sub₁ sub₂ : LCGParseTree Sym N),
      sub₁.height ≤ n →
      SubtreeOcc t₁ l r₁ sub₁ → SubtreeOcc t₂ l r₂ sub₂ →
      sub₁.root = sub₂.root → sub₁ = sub₂ := by
    intro n
    induction n with
    | zero =>
        intro l r₁ r₂ sub₁ sub₂ hle hocc₁ hocc₂ hsr
        have hp₁ := subtreeOcc_props hv₁ hocc₁
        have hp₂ := subtreeOcc_props hv₂ hocc₂
        have hsuf : sub₁.yield ++ r₁ = sub₂.yield ++ r₂ := by
          have h1 : l ++ (sub₁.yield ++ r₁) = l ++ (sub₂.yield ++ r₂) := by
            rw [← List.append_assoc, hp₁.2.1, hyield, ← hp₂.2.1, List.append_assoc]
          exact append_cancel_left h1
        have hrhs : sub₁.rootRHS = sub₂.rootRHS := by
          have p₁ := hll.predict t₁ l r₁ sub₁ hv₁ hroot₁ hocc₁
          have p₂ := hll.predict t₂ l r₂ sub₂ hv₂ hroot₂ hocc₂
          rw [hsr, hsuf] at p₁
          rw [p₁] at p₂
          exact Option.some.inj p₂
        cases sub₁ with
        | term A y₁ =>
            cases sub₂ with
            | term B y₂ =>
                simp only [LCGParseTree.root] at hsr
                simp only [LCGParseTree.rootRHS, LCGRHS.term.injEq] at hrhs
                rw [hsr, hrhs]
            | conj _ _ _ _ => simp [LCGParseTree.rootRHS] at hrhs
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro l r₁ r₂ sub₁ sub₂ hle hocc₁ hocc₂ hsr
        have hp₁ := subtreeOcc_props hv₁ hocc₁
        have hp₂ := subtreeOcc_props hv₂ hocc₂
        have hsuf : sub₁.yield ++ r₁ = sub₂.yield ++ r₂ := by
          have h1 : l ++ (sub₁.yield ++ r₁) = l ++ (sub₂.yield ++ r₂) := by
            rw [← List.append_assoc, hp₁.2.1, hyield, ← hp₂.2.1, List.append_assoc]
          exact append_cancel_left h1
        have hrhs : sub₁.rootRHS = sub₂.rootRHS := by
          have p₁ := hll.predict t₁ l r₁ sub₁ hv₁ hroot₁ hocc₁
          have p₂ := hll.predict t₂ l r₂ sub₂ hv₂ hroot₂ hocc₂
          rw [hsr, hsuf] at p₁
          rw [p₁] at p₂
          exact Option.some.inj p₂
        cases sub₁ with
        | term A y₁ =>
            cases sub₂ with
            | term B y₂ =>
                simp only [LCGParseTree.root] at hsr
                simp only [LCGParseTree.rootRHS, LCGRHS.term.injEq] at hrhs
                rw [hsr, hrhs]
            | conj _ _ _ _ => simp [LCGParseTree.rootRHS] at hrhs
        | conj A cs₁ w₁ ch₁ =>
            cases sub₂ with
            | term _ _ => simp [LCGParseTree.rootRHS] at hrhs
            | conj B cs₂ w₂ ch₂ =>
                simp only [LCGParseTree.root] at hsr
                simp only [LCGParseTree.rootRHS, LCGRHS.conj.injEq] at hrhs
                subst hsr; subst hrhs
                rcases hp₁.1 with ⟨_, hne, hch₁⟩
                rcases hp₂.1 with ⟨_, _, hch₂⟩
                have hcheq : ch₁ = ch₂ :=
                  lcg_children_unique
                    hch₁ hch₂ fun c u₁ u₂ hp₁' hp₂' => by
                      have hc₁ := validChildren_childPair hch₁ hp₁'
                      have hc₂ := validChildren_childPair hch₂ hp₂'
                      have ho₁ : SubtreeOcc t₁ (l ++ c.left) (c.right ++ r₁) u₁ := by
                        simpa using hocc₁.trans (.step hp₁' (.here u₁))
                      have ho₂ : SubtreeOcc t₂ (l ++ c.left) (c.right ++ r₂) u₂ := by
                        simpa using hocc₂.trans (.step hp₂' (.here u₂))
                      have hh : u₁.height ≤ n := by
                        have hchh := childPair_height_le hp₁'
                        simp only [LCGParseTree.height] at hle
                        omega
                      exact ih (l ++ c.left) (c.right ++ r₁) (c.right ++ r₂) u₁ u₂ hh ho₁ ho₂
                        (hc₁.2.1.trans hc₂.2.1.symm)
                subst hcheq
                cases cs₁ with
                | nil => exact absurd rfl hne
                | cons c0 cs' =>
                    cases ch₁ with
                    | nil => cases hch₁
                    | cons u0 us0 =>
                        have hw : w₁ = w₂ := by
                          rw [← hch₁.2.2.1, ← hch₂.2.2.1]
                        rw [hw]
  exact aux sub₁.height l r₁ r₂ sub₁ sub₂ (Nat.le_refl _) hocc₁ hocc₂ hsubroot

/-! ## Section 4: Lemma 2 (Left-Recursion Elimination, Claims 1–6) -/

/-- A left-chain occurrence `LeftChainOcc sub tail node` traces a path of left-recursive steps
    (`c.left = []`) from the root of `sub` down to `node`, accumulating right-tails `tail`
    (`node.yield ++ tail = sub.yield`). -/
inductive LeftChainOcc {Sym N : Type} :
    LCGParseTree Sym N → List Sym → LCGParseTree Sym N → Prop where
  | here (t : LCGParseTree Sym N) : LeftChainOcc t [] t
  | step {A : N} {cs : List (Conjunct Sym N)} {w : List Sym} {ch : LCGTreeList Sym N}
      {c : Conjunct Sym N} {child node : LCGParseTree Sym N} {tail : List Sym}
      (hpair : ChildPair cs ch c child) (hleft : c.left = [])
      (hsub : LeftChainOcc child tail node) :
      LeftChainOcc (.conj A cs w ch) (tail ++ c.right) node

/-- Every `LeftChainOcc` is a `SubtreeOcc` with empty left prefix `[]`. -/
theorem leftChainOcc_to_subtreeOcc {Sym N : Type} {sub node : LCGParseTree Sym N} {tail : List Sym}
    (h : LeftChainOcc sub tail node) : SubtreeOcc sub [] tail node := by
  induction h with
  | here t => exact .here t
  | step hpair hleft _ ih =>
      simpa [hleft] using SubtreeOcc.step hpair ih

mutual
  /-- Maximum left-recursive chain depth rooted at a tree node. -/
  def leftDepth {Sym N : Type} : LCGParseTree Sym N → Nat
    | .term _ _ => 0
    | .conj _ cs _ ch => leftDepthChildren cs ch

  /-- Maximum left-recursive chain depth across a conjunct/child list. -/
  def leftDepthChildren {Sym N : Type} : List (Conjunct Sym N) → LCGTreeList Sym N → Nat
    | c :: cs, .cons t ts =>
        let here := if c.left.isEmpty then leftDepth t + 1 else 0
        Nat.max here (leftDepthChildren cs ts)
    | _, _ => 0
end

/-- Every tree has a left-chain of length `leftDepth t` realizing distinct nonterminals when
    embedded in a valid `LL(k)` parse tree; hence `leftDepth t < G.nonterms.length`. -/
private theorem exists_leftChain_nodes {Sym N : Type} (t : LCGParseTree Sym N) :
    ∃ nodes : List (List Sym × LCGParseTree Sym N),
      nodes.length = leftDepth t + 1 ∧
      (∀ p ∈ nodes, LeftChainOcc t p.1 p.2) ∧
      nodes.Pairwise (fun p q => p.2.height > q.2.height) := by
  have aux : ∀ n (t : LCGParseTree Sym N), t.height ≤ n →
      ∃ nodes : List (List Sym × LCGParseTree Sym N),
        nodes.length = leftDepth t + 1 ∧
        (∀ p ∈ nodes, LeftChainOcc t p.1 p.2) ∧
        nodes.Pairwise (fun p q => p.2.height > q.2.height) := by
    intro n
    induction n with
    | zero =>
        intro t hle
        cases t with
        | term A y =>
            refine ⟨[([], .term A y)], by simp [leftDepth], ?_, by simp⟩
            intro p hp; simp at hp; subst hp; exact .here _
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro t hle
        cases t with
        | term A y =>
            refine ⟨[([], .term A y)], by simp [leftDepth], ?_, by simp⟩
            intro p hp; simp at hp; subst hp; exact .here _
        | conj A cs w ch =>
            by_cases h0 : leftDepthChildren cs ch = 0
            · refine ⟨[([], .conj A cs w ch)], by simp [leftDepth, h0], ?_, by simp⟩
              intro p hp; simp at hp; subst hp; exact .here _
            · have hchild : ∃ c u, ChildPair cs ch c u ∧ c.left = [] ∧
                  leftDepth u + 1 = leftDepthChildren cs ch := by
                clear ih hle
                induction cs generalizing ch with
                | nil => simp [leftDepthChildren] at h0
                | cons c0 cs' ihc =>
                    cases ch with
                    | nil => simp [leftDepthChildren] at h0
                    | cons u0 us0 =>
                        simp only [leftDepthChildren] at h0 ⊢
                        by_cases hge : (if c0.left.isEmpty then leftDepth u0 + 1 else 0) ≥
                            leftDepthChildren cs' us0
                        · have hmax : Nat.max (if c0.left.isEmpty then leftDepth u0 + 1 else 0)
                              (leftDepthChildren cs' us0) =
                              (if c0.left.isEmpty then leftDepth u0 + 1 else 0) :=
                            Nat.max_eq_left hge
                          rw [hmax] at h0 ⊢
                          cases hcl : c0.left with
                          | nil =>
                              exact ⟨c0, u0, .head .., hcl, by simp⟩
                          | cons _ _ =>
                              simp [hcl] at h0
                        · have hmax : Nat.max (if c0.left.isEmpty then leftDepth u0 + 1 else 0)
                              (leftDepthChildren cs' us0) = leftDepthChildren cs' us0 :=
                            Nat.max_eq_right (Nat.le_of_not_ge hge)
                          rw [hmax] at h0 ⊢
                          rcases ihc us0 h0 with ⟨c, u, hp, hcl, hd⟩
                          exact ⟨c, u, .tail hp, hcl, hd⟩
              rcases hchild with ⟨c, u, hp, hcl, hd⟩
              have hu_lt : u.height < (LCGParseTree.conj A cs w ch).height := by
                have := childPair_height_le hp
                simp only [LCGParseTree.height]
                omega
              rcases ih u (by omega) with ⟨nodes, hlen, hocc, hpw⟩
              refine ⟨([], .conj A cs w ch) :: nodes.map (fun p => (p.1 ++ c.right, p.2)),
                by simp [leftDepth, ← hd, hlen], ?_, ?_⟩
              · intro p hp'
                rcases List.mem_cons.mp hp' with rfl | hmem
                · exact .here _
                · rcases List.mem_map.mp hmem with ⟨q, hq, rfl⟩
                  exact .step hp hcl (hocc q hq)
              · refine List.pairwise_cons.mpr ⟨?_, ?_⟩
                · intro p hp'
                  rcases List.mem_map.mp hp' with ⟨q, hq, rfl⟩
                  have hqocc := leftChainOcc_to_subtreeOcc (hocc q hq)
                  have hqh : q.2.height ≤ u.height := by
                    have hsub_le : ∀ {x y : LCGParseTree Sym N} {lx rx : List Sym},
                        SubtreeOcc x lx rx y → y.height ≤ x.height := by
                      intro x y lx rx ho
                      induction ho with
                      | here _ => exact Nat.le_refl _
                      | step hp2 _ ih2 =>
                          have := childPair_height_le hp2
                          simp only [LCGParseTree.height]
                          omega
                    exact hsub_le hqocc
                  dsimp only
                  omega
                · exact List.Pairwise.map _ (fun a b h => h) hpw
  exact aux t.height t (Nat.le_refl _)

/-- In an `LL(k)` grammar, every subtree of a valid parse tree has left-chain depth strictly less
    than `G.nonterms.length` (since no nonterminal can repeat along a left chain by Lemma 1). -/
theorem leftDepth_lt_nonterms {Sym N : Type} [DecidableEq N] {G : LCGGrammar Sym N}
    {tbl : LLTable Sym N} {k : Nat} (hll : IsLLk G tbl k)
    {t sub : LCGParseTree Sym N} {l r : List Sym}
    (hv : ValidTree G t) (hroot : t.root = G.start) (hocc : SubtreeOcc t l r sub) :
    leftDepth sub < G.nonterms.length := by
  rcases exists_leftChain_nodes sub with ⟨nodes, hlen, hlcs, hpw⟩
  let roots := nodes.map fun p => p.2.root
  have hnd : roots.Nodup := by
    have hpw_ne : nodes.Pairwise (fun p q => p.2.root ≠ q.2.root) := by
      refine List.Pairwise.imp_of_mem ?_ hpw
      intro p q hp hq hgt hreq
      have hocc_p : SubtreeOcc t l (p.1 ++ r) p.2 := by
        simpa using hocc.trans (leftChainOcc_to_subtreeOcc (hlcs p hp))
      have hocc_q : SubtreeOcc t l (q.1 ++ r) q.2 := by
        simpa using hocc.trans (leftChainOcc_to_subtreeOcc (hlcs q hq))
      have heq := lcg_subtree_unique hll hv hroot hv hroot rfl hocc_p hocc_q hreq
      rw [heq] at hgt
      exact Nat.lt_irrefl _ hgt
    exact List.pairwise_map.mpr hpw_ne
  have hsub : ∀ A ∈ roots, A ∈ G.nonterms := by
    intro A hA
    rcases List.mem_map.mp hA with ⟨p, hp, rfl⟩
    have hocc_p : SubtreeOcc t l (p.1 ++ r) p.2 := by
      simpa using hocc.trans (leftChainOcc_to_subtreeOcc (hlcs p hp))
    exact validTree_root_mem_nonterms (subtreeOcc_props hv hocc_p).1
  have hle := nodup_length_le_of_subset hnd hsub
  simp only [roots, List.length_map, hlen] at hle
  omega

/-- Combine the branch results of expanding a list of conjuncts in Lemma 2:
    if any branch reaches a terminal string, return the first such terminal string (`Sum.inl`);
    otherwise concatenate all normal conjunct lists (`Sum.inr`). -/
def combineBranches {Sym N : Type} :
    List (Sum (List Sym) (List (Conjunct Sym N))) → Sum (List Sym) (List (Conjunct Sym N))
  | [] => .inr []
  | .inl y :: _ => .inl y
  | .inr cs :: rest =>
      match combineBranches rest with
      | .inl y => .inl y
      | .inr cs' => .inr (cs ++ cs')

/-- Convert a combined branch result into an `LCGRHS`. -/
def branchToRHS {Sym N : Type} : Sum (List Sym) (List (Conjunct Sym N)) → LCGRHS Sym N
  | .inl y => .term y
  | .inr cs => .conj cs

/-- Append a right-tail `v` to every conjunct in a list. -/
def appendRightTail {Sym N : Type} (v : List Sym) (cs : List (Conjunct Sym N)) :
    List (Conjunct Sym N) :=
  cs.map fun c => ⟨c.left, c.nt, c.right ++ v⟩

mutual
  /-- Compute the exact non-left-recursive rule RHS represented by the left-chain skeleton of a
      parse tree `t` (independent of any table or fuel). -/
  def leftExpandTree {Sym N : Type} : LCGParseTree Sym N → LCGRHS Sym N
    | .term _ y => .term y
    | .conj _ cs _ ch => branchToRHS (combineBranches (leftExpandTreeChildren cs ch))

  /-- Compute the branch expansion list for the children of a conjunction node. -/
  def leftExpandTreeChildren {Sym N : Type} :
      List (Conjunct Sym N) → LCGTreeList Sym N → List (Sum (List Sym) (List (Conjunct Sym N)))
    | c :: cs, .cons t ts =>
        let br :=
          if c.left.isEmpty then
            match leftExpandTree t with
            | .term y => .inl (y ++ c.right)
            | .conj cs' => .inr (appendRightTail c.right cs')
          else
            .inr [c]
        br :: leftExpandTreeChildren cs ts
    | _, _ => []
end

/-- Fuel-bounded table-driven left-chain expansion (`leftExpandAux tbl x fuel A`), computing the
    exact non-left-recursive rule for `(A, x)` directly from the `LL(k)` table `tbl`. -/
def leftExpandAux {Sym N : Type} (tbl : LLTable Sym N) (x : List Sym) :
    Nat → N → Option (LCGRHS Sym N)
  | fuel, A =>
      match tbl A x with
      | none => none
      | some (.term y) => some (.term y)
      | some (.conj cs) =>
          match fuel with
          | 0 =>
              if cs.all (fun c => !c.left.isEmpty) then
                some (.conj cs)
              else none
          | fuel' + 1 =>
              let rec expandList :
                  List (Conjunct Sym N) → Option (List (Sum (List Sym) (List (Conjunct Sym N))))
                | [] => some []
                | c :: rest =>
                    if c.left.isEmpty then
                      match leftExpandAux tbl x fuel' c.nt with
                      | none => none
                      | some (.term y) =>
                          (expandList rest).map fun bs => .inl (y ++ c.right) :: bs
                      | some (.conj cs') =>
                          (expandList rest).map fun bs =>
                            .inr (appendRightTail c.right cs') :: bs
                    else
                      (expandList rest).map fun bs => .inr [c] :: bs
              (expandList cs).map (fun bs => branchToRHS (combineBranches bs))

/-- Auxiliary lemma: `combineBranches (leftExpandTreeChildren cs ch) = .inr cs` when all conjuncts
    in `cs` have nonempty left prefix. -/
private theorem combineBranches_normal_children {Sym N : Type} {G : LCGGrammar Sym N}
    {cs : List (Conjunct Sym N)} {w : List Sym} {ch : LCGTreeList Sym N}
    (hch : ValidChildren G cs w ch)
    (hall : cs.all (fun c => !c.left.isEmpty) = true) :
    combineBranches (leftExpandTreeChildren cs ch) = .inr cs := by
  induction cs generalizing ch with
  | nil =>
      cases ch with
      | nil => rfl
      | cons _ _ => cases hch
  | cons c cs ih =>
      cases ch with
      | nil => cases hch
      | cons t ts =>
          simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hall
          simp only [leftExpandTreeChildren, hall.1, Bool.false_eq_true, ↓reduceIte,
            combineBranches, ih hch.2.2.2 hall.2, List.singleton_append]

/-- **Coincidence Lemma (Claim 1 & Claim 2 generalized):** If every left-chain node `u` of a valid
    parse tree `t` matches `tbl u.root x = some u.rootRHS` and `fuel ≥ leftDepth t`, then the
    table-driven `leftExpandAux tbl x fuel t.root` equals `some (leftExpandTree t)`. -/
theorem leftExpandAux_eq_leftExpandTree {Sym N : Type} {G : LCGGrammar Sym N}
    {tbl : LLTable Sym N} {x : List Sym} {t : LCGParseTree Sym N} {fuel : Nat}
    (hv : ValidTree G t)
    (hmatch : ∀ tail u, LeftChainOcc t tail u → tbl u.root x = some u.rootRHS)
    (hfuel : leftDepth t ≤ fuel) :
    leftExpandAux tbl x fuel t.root = some (leftExpandTree t) := by
  induction fuel generalizing t with
  | zero =>
      cases t with
      | term A y =>
          have hm := hmatch [] (.term A y) (.here _)
          simp only [LCGParseTree.root, LCGParseTree.rootRHS] at hm
          rw [leftExpandAux]
          simp [LCGParseTree.root, hm, leftExpandTree]
      | conj A cs w ch =>
          have hm := hmatch [] (.conj A cs w ch) (.here _)
          simp only [LCGParseTree.root, LCGParseTree.rootRHS] at hm
          have hd0 : leftDepthChildren cs ch = 0 := by
            simp only [leftDepth] at hfuel; omega
          have hall : cs.all (fun c => !c.left.isEmpty) = true := by
            have aux : ∀ cs ch, ValidChildren G cs w ch → leftDepthChildren cs ch = 0 →
                cs.all (fun c => !c.left.isEmpty) = true := by
              intro cs ch hch hd
              induction cs generalizing ch with
              | nil => rfl
              | cons c cs' ih =>
                  cases ch with
                  | nil => cases hch
                  | cons u us =>
                      simp only [leftDepthChildren] at hd
                      have hne : c.left.isEmpty = false := by
                        cases hb : c.left.isEmpty with
                        | false => rfl
                        | true =>
                            have h1 : leftDepth u + 1 ≤ 0 := by
                              rw [← hd]
                              simpa [hb] using Nat.le_max_left
                                (if c.left.isEmpty then leftDepth u + 1 else 0)
                                (leftDepthChildren cs' us)
                            omega
                      have hrest : leftDepthChildren cs' us = 0 :=
                        Nat.eq_zero_of_le_zero (hd ▸ Nat.le_max_right _ _)
                      simp [List.all_cons, hne, ih us hch.2.2.2 hrest]
            exact aux cs ch hv.2.2 hd0
          rw [leftExpandAux]
          simp only [LCGParseTree.root, hm, hall, ↓reduceIte, leftExpandTree]
          rw [combineBranches_normal_children hv.2.2 hall]
          rfl
  | succ fuel' ih =>
      cases t with
      | term A y =>
          have hm := hmatch [] (.term A y) (.here _)
          simp only [LCGParseTree.root, LCGParseTree.rootRHS] at hm
          rw [leftExpandAux]
          simp [LCGParseTree.root, hm, leftExpandTree]
      | conj A cs w ch =>
          have hm := hmatch [] (.conj A cs w ch) (.here _)
          simp only [LCGParseTree.root, LCGParseTree.rootRHS] at hm
          simp only [leftExpandAux, LCGParseTree.root, hm, leftExpandTree]
          suffices hexp :
              leftExpandAux.expandList tbl x fuel' cs = some (leftExpandTreeChildren cs ch) by
            simp [hexp]
          have hch := hv.2.2
          have hdle : leftDepthChildren cs ch ≤ fuel' + 1 := hfuel
          have hstep : ∀ c u, ChildPair cs ch c u → c.left = [] →
              leftExpandAux tbl x fuel' c.nt = some (leftExpandTree u) := by
            intro c u hp hcl
            have hcu := validChildren_childPair hch hp
            have hmu : ∀ tail node, LeftChainOcc u tail node →
                tbl node.root x = some node.rootRHS := fun tail node hlc =>
              hmatch (tail ++ c.right) node (.step hp hcl hlc)
            have hdu : leftDepth u ≤ fuel' := by
              have aux : ∀ cs₀ ch₀ (c₀ : Conjunct Sym N) (u₀ : LCGParseTree Sym N),
                  ChildPair cs₀ ch₀ c₀ u₀ → c₀.left = [] →
                  leftDepth u₀ + 1 ≤ leftDepthChildren cs₀ ch₀ := by
                intro cs₀ ch₀ c₀ u₀ hp' hcl'
                induction hp' with
                | head _ _ _ _ =>
                    simp only [leftDepthChildren, hcl', List.isEmpty_nil, ↓reduceIte]
                    exact Nat.le_max_left _ _
                | tail _ ihp =>
                    simp only [leftDepthChildren]
                    exact Nat.le_trans (ihp hcl') (Nat.le_max_right _ _)
              have := aux cs ch c u hp hcl
              omega
            rw [← hcu.2.1]
            exact ih hcu.1 hmu hdu
          clear hm hmatch hfuel ih hv
          induction cs generalizing ch with
          | nil =>
              cases ch with
              | nil => simp [leftExpandAux.expandList, leftExpandTreeChildren]
              | cons _ _ => cases hch
          | cons c cs' ihc =>
              cases ch with
              | nil => cases hch
              | cons u us =>
                  have hrec := ihc us hch.2.2.2
                    (Nat.le_trans (Nat.le_max_right _ _) hdle)
                    (fun c' u' hp' => hstep c' u' (.tail hp'))
                  simp only [leftExpandAux.expandList, leftExpandTreeChildren]
                  cases hcl : c.left with
                  | nil =>
                      have hcall := hstep c u (.head ..) hcl
                      simp only [List.isEmpty_nil, ↓reduceIte, hcall]
                      cases leftExpandTree u <;> simp [hrec]
                  | cons a as =>
                      simp [hrec]

/-- Structural properties of `leftExpandTree t` on a valid parse tree `t`:
    1. It is never left-recursive (`¬ IsLeftRecRHS`).
    2. If it returns `.term y`, then `y = t.yield`.
    3. If it returns `.conj cs`, then `cs ≠ []`, every conjunct in `cs` has `c.left ≠ []`, and
       every `c ∈ cs` is realized by a strict subtree `child` of `t` with `c.left ++ child.yield
       ++ c.right = t.yield`. -/
theorem leftExpandTree_props {Sym N : Type} {G : LCGGrammar Sym N} {t : LCGParseTree Sym N}
    (hv : ValidTree G t) :
    ¬ IsLeftRecRHS (leftExpandTree t) ∧
    (∀ y, leftExpandTree t = .term y → y = t.yield) ∧
    (∀ cs, leftExpandTree t = .conj cs →
      cs ≠ [] ∧
      ∀ c ∈ cs, c.left ≠ [] ∧
        ∃ child, SubtreeOcc t c.left c.right child ∧ child.root = c.nt ∧
          child.height < t.height) := by
  have aux : ∀ n (t : LCGParseTree Sym N), t.height ≤ n → ValidTree G t →
      ¬ IsLeftRecRHS (leftExpandTree t) ∧
      (∀ y, leftExpandTree t = .term y → y = t.yield) ∧
      (∀ cs, leftExpandTree t = .conj cs →
        cs ≠ [] ∧
        ∀ c ∈ cs, c.left ≠ [] ∧
          ∃ child, SubtreeOcc t c.left c.right child ∧ child.root = c.nt ∧
            child.height < t.height) := by
    intro n
    induction n with
    | zero =>
        intro t hle hv
        cases t with
        | term A y =>
            refine ⟨by simp [leftExpandTree, IsLeftRecRHS], ?_, ?_⟩
            · intro y' hy; simp [leftExpandTree] at hy; exact hy.symm
            · intro cs hcs; simp [leftExpandTree] at hcs
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro t hle hv
        cases t with
        | term A y =>
            refine ⟨by simp [leftExpandTree, IsLeftRecRHS], ?_, ?_⟩
            · intro y' hy; simp [leftExpandTree] at hy; exact hy.symm
            · intro cs hcs; simp [leftExpandTree] at hcs
        | conj A cs w ch =>
            rcases hv with ⟨_, hne, hch⟩
            have hbranch : ∀ bs, bs = leftExpandTreeChildren cs ch →
                (∀ y, combineBranches bs = .inl y → y = w) ∧
                (∀ cs', combineBranches bs = .inr cs' →
                  (cs ≠ [] → cs' ≠ []) ∧
                  ∀ c ∈ cs', c.left ≠ [] ∧
                    ∃ child, SubtreeOcc (.conj A cs w ch) c.left c.right child ∧
                      child.root = c.nt ∧ child.height < (LCGParseTree.conj A cs w ch).height) := by
              have hch_props : ∀ cs₀ ch₀, ValidChildren G cs₀ w ch₀ →
                  (∀ c u, ChildPair cs₀ ch₀ c u → ChildPair cs ch c u) →
                  (∀ y, combineBranches (leftExpandTreeChildren cs₀ ch₀) = .inl y → y = w) ∧
                  (∀ cs', combineBranches (leftExpandTreeChildren cs₀ ch₀) = .inr cs' →
                    (cs₀ ≠ [] → cs' ≠ []) ∧
                    ∀ c ∈ cs', c.left ≠ [] ∧
                      ∃ child, SubtreeOcc (.conj A cs w ch) c.left c.right child ∧
                        child.root = c.nt ∧
                        child.height < (LCGParseTree.conj A cs w ch).height) := by
                intro cs₀ ch₀ hch₀ hlift
                induction cs₀ generalizing ch₀ with
                | nil =>
                    cases ch₀ with
                    | nil =>
                        refine ⟨fun y hy => by simp [leftExpandTreeChildren, combineBranches] at hy,
                          fun cs' hcs' => ?_⟩
                        simp only [leftExpandTreeChildren, combineBranches, Sum.inr.injEq] at hcs'
                        subst hcs'
                        exact ⟨fun h => absurd rfl h, fun c hc => by cases hc⟩
                    | cons _ _ => cases hch₀
                | cons c0 cs0 ih0 =>
                    cases ch₀ with
                    | nil => cases hch₀
                    | cons u0 us0 =>
                        rcases hch₀ with ⟨hu0v, hu0r, hu0s, hus0⟩
                        have hp0 : ChildPair cs ch c0 u0 := hlift c0 u0 (.head ..)
                        have hu0h : u0.height ≤ n := by
                          have := childPair_height_le hp0
                          simp only [LCGParseTree.height] at hle; omega
                        have hih_u0 := ih u0 hu0h hu0v
                        have hrec := ih0 us0 hus0 (fun c u hp => hlift c u (.tail hp))
                        simp only [leftExpandTreeChildren]
                        cases hcl : c0.left with
                        | nil =>
                            simp only [List.isEmpty_nil, ↓reduceIte]
                            cases hlex : leftExpandTree u0 with
                            | term y0 =>
                                simp only [combineBranches]
                                refine ⟨fun y hy => ?_, fun cs' hcs' => by cases hcs'⟩
                                injection hy with hy
                                have hy0 := hih_u0.2.1 y0 hlex
                                rw [← hy, hy0, ← hu0s, hcl, List.nil_append]
                            | conj cs_u =>
                                simp only [combineBranches]
                                cases hcb : combineBranches (leftExpandTreeChildren cs0 us0) with
                                | inl y1 =>
                                    refine ⟨fun y hy => ?_, fun cs' hcs' => by cases hcs'⟩
                                    injection hy with hy
                                    rw [← hy]; exact hrec.1 y1 hcb
                                | inr cs_rest =>
                                    refine ⟨(fun y hy => by cases hy), fun cs' hcs' => ?_⟩
                                    injection hcs' with hcs'
                                    subst hcs'
                                    rcases hih_u0.2.2 cs_u hlex with ⟨hcsu_ne, hcsu_p⟩
                                    refine ⟨fun _ => ?_, fun c hc => ?_⟩
                                    · intro hempty
                                      have h1 := (List.append_eq_nil_iff.mp hempty).1
                                      simp only [appendRightTail, List.map_eq_nil_iff] at h1
                                      exact hcsu_ne h1
                                    · rcases List.mem_append.mp hc with hmem1 | hmem2
                                      · rcases List.mem_map.mp hmem1 with ⟨c', hc', rfl⟩
                                        rcases hcsu_p c' hc' with ⟨hcl', child, hocc', hr', hh'⟩
                                        refine ⟨hcl', child, ?_, hr', ?_⟩
                                        · have hs := SubtreeOcc.step (A := A) (w := w) hp0 hocc'
                                          simpa [hcl] using hs
                                        · have := childPair_height_le hp0
                                          simp only [LCGParseTree.height]; omega
                                      · exact (hrec.2 cs_rest hcb).2 c hmem2
                        | cons a as =>
                            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                              combineBranches]
                            cases hcb : combineBranches (leftExpandTreeChildren cs0 us0) with
                            | inl y1 =>
                                refine ⟨fun y hy => ?_, fun cs' hcs' => by cases hcs'⟩
                                injection hy with hy
                                rw [← hy]; exact hrec.1 y1 hcb
                            | inr cs_rest =>
                                refine ⟨(fun y hy => by cases hy), fun cs' hcs' => ?_⟩
                                injection hcs' with hcs'
                                subst hcs'
                                refine ⟨fun _ => by simp, fun c hc => ?_⟩
                                rcases List.mem_cons.mp hc with rfl | hmem2
                                · refine ⟨by simp [hcl], u0, ?_, hu0r, ?_⟩
                                  · simpa using SubtreeOcc.step hp0 (.here u0)
                                  · have := childPair_height_le hp0
                                    simp only [LCGParseTree.height]; omega
                                · exact (hrec.2 cs_rest hcb).2 c hmem2
              intro bs hbs
              subst hbs
              exact hch_props cs ch hch (fun _ _ hp => hp)
            rcases hbranch _ rfl with ⟨h_inl, h_inr⟩
            simp only [leftExpandTree]
            cases hcb : combineBranches (leftExpandTreeChildren cs ch) with
            | inl y0 =>
                simp only [branchToRHS]
                refine ⟨by simp [IsLeftRecRHS], fun y hy => ?_, fun _ h => by cases h⟩
                injection hy with hy; rw [← hy]; exact h_inl y0 hcb
            | inr cs' =>
                simp only [branchToRHS]
                rcases h_inr cs' hcb with ⟨hne', hmem'⟩
                refine ⟨?_, (fun _ h => by cases h), fun cs'' h => ?_⟩
                · rintro ⟨c, hc, hcl⟩
                  exact (hmem' c hc).1 hcl
                · injection h with h; subst h
                  exact ⟨hne' hne, hmem'⟩
  exact aux t.height t (Nat.le_refl _) hv

/-- Every conjunct produced by `leftExpandTree` on a valid tree satisfies `RuleWF` (all
    nonterminals in `G.nonterms`, all terminals in `G.terminals`, and `cs ≠ []`). -/
theorem leftExpandTree_ruleWF {Sym N : Type} {G : LCGGrammar Sym N} {t : LCGParseTree Sym N}
    (hv : ValidTree G t) : RuleWF G.nonterms G.terminals ⟨t.root, leftExpandTree t⟩ := by
  refine ⟨validTree_root_mem_nonterms hv, ?_⟩
  rcases leftExpandTree_props hv with ⟨_, hterm, hconj⟩
  cases hlex : leftExpandTree t with
  | term y =>
      rw [hterm y hlex]
      exact validTree_yield_mem_terminals hv
  | conj cs =>
      rcases hconj cs hlex with ⟨hne, hcs⟩
      refine ⟨hne, fun c hc => ?_⟩
      rcases hcs c hc with ⟨_, child, hocc, hroot, _⟩
      have hsp := subtreeOcc_props hv hocc
      have hty := validTree_yield_mem_terminals hv
      refine ⟨hroot ▸ validTree_root_mem_nonterms hsp.1, ?_, ?_⟩
      · intro a ha
        apply hty a
        rw [← hsp.2.1]
        simp [ha]
      · intro a ha
        apply hty a
        rw [← hsp.2.1]
        simp [ha]

/-- Predicate asserting that `(A, x)` occurs as a subtree lookahead in some valid parse tree of `G`
    with `leftExpandTree sub = rhs`. -/
def ReachableExpandedRule {Sym N : Type} (G : LCGGrammar Sym N) (k : Nat)
    (A : N) (x : List Sym) (rhs : LCGRHS Sym N) : Prop :=
  ∃ t l r sub,
    ValidTree G t ∧ t.root = G.start ∧ SubtreeOcc t l r sub ∧
    sub.root = A ∧ firstK k (sub.yield ++ r) = x ∧ leftExpandTree sub = rhs

/-- Key grafting helper for Claim 4: given a valid tree `t` in `G` with `leftExpandTree t = .conj cs`
    and a valid list of replacement subtrees `ch'` in `G` matching `cs` with common yield `w'`,
    graft `ch'` onto the normal leaves of `t`'s left-chain skeleton to build a valid tree `t'` in `G`
    with `t'.root = t.root`, `t'.yield = w'`, `leftExpandTree t' = .conj cs`, and every `(c, u')`
    pair in `(cs, ch')` occurring at `(c.left, c.right)` inside `t'`. -/
private theorem graft_left_skeleton {Sym N : Type} {G : LCGGrammar Sym N}
    {t : LCGParseTree Sym N} {cs : List (Conjunct Sym N)} {w' : List Sym} {ch' : LCGTreeList Sym N}
    (hv : ValidTree G t) (hlex : leftExpandTree t = .conj cs)
    (hch' : ValidChildren G cs w' ch') :
    ∃ t', ValidTree G t' ∧ t'.root = t.root ∧ t'.yield = w' ∧
      leftExpandTree t' = .conj cs ∧
      ∀ c u', ChildPair cs ch' c u' → SubtreeOcc t' c.left c.right u' := by
  have aux : ∀ n (t : LCGParseTree Sym N) (cs : List (Conjunct Sym N)) (w' : List Sym)
      (ch' : LCGTreeList Sym N),
      t.height ≤ n → ValidTree G t → leftExpandTree t = .conj cs →
      ValidChildren G cs w' ch' →
      ∃ t', ValidTree G t' ∧ t'.root = t.root ∧ t'.yield = w' ∧
        leftExpandTree t' = .conj cs ∧
        ∀ c u', ChildPair cs ch' c u' → SubtreeOcc t' c.left c.right u' := by
    intro n
    induction n with
    | zero =>
        intro t cs w' ch' hle hv hlex _
        cases t with
        | term _ _ => simp [leftExpandTree] at hlex
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro t cs w' ch' hle hv hlex hch'
        cases t with
        | term _ _ => simp [leftExpandTree] at hlex
        | conj A origCs w origCh =>
            rcases hv with ⟨hrule, hne, horigCh⟩
            simp only [leftExpandTree] at hlex
            cases hcb : combineBranches (leftExpandTreeChildren origCs origCh) with
            | inl _ => simp [hcb, branchToRHS] at hlex
            | inr cs_comb =>
                simp only [hcb, branchToRHS, LCGRHS.conj.injEq] at hlex
                subst hlex
                -- Helper splitting ValidChildren across list append
                have splitVC : ∀ {l1 l2 : List (Conjunct Sym N)} {z : List Sym}
                    {tl : LCGTreeList Sym N}, ValidChildren G (l1 ++ l2) z tl →
                    ∃ tl1 tl2, ValidChildren G l1 z tl1 ∧ ValidChildren G l2 z tl2 ∧
                      ∀ c u, ChildPair (l1 ++ l2) tl c u →
                        ChildPair l1 tl1 c u ∨ ChildPair l2 tl2 c u := by
                  intro l1
                  induction l1 with
                  | nil =>
                      intro l2 z tl hvc
                      exact ⟨.nil, tl, trivial, hvc, fun c u hp => Or.inr hp⟩
                  | cons c0 l1' ih1 =>
                      intro l2 z tl hvc
                      cases tl with
                      | nil => cases hvc
                      | cons u0 us0 =>
                          rcases hvc with ⟨hu0, hr0, hs0, hus0⟩
                          rcases ih1 hus0 with ⟨tl1', tl2, hvc1', hvc2, hpair⟩
                          refine ⟨.cons u0 tl1', tl2, ⟨hu0, hr0, hs0, hvc1'⟩, hvc2, fun c u hp => ?_⟩
                          cases hp with
                          | head => exact Or.inl (.head ..)
                          | tail hp' =>
                              rcases hpair c u hp' with h1 | h2
                              · exact Or.inl (.tail h1)
                              · exact Or.inr h2
                -- Strip common right suffix `v` from `ValidChildren G (appendRightTail v cs_u) w' ch_u`
                have unshiftVC : ∀ {v : List Sym} {l : List (Conjunct Sym N)} {tl : LCGTreeList Sym N},
                    l ≠ [] → ValidChildren G (appendRightTail v l) w' tl →
                    ∃ w_sub, w_sub ++ v = w' ∧ ValidChildren G l w_sub tl ∧
                      ∀ c' u, ChildPair (appendRightTail v l) tl c' u →
                        ∃ c, c' = ⟨c.left, c.nt, c.right ++ v⟩ ∧ ChildPair l tl c u := by
                  intro v l tl hlne hvc
                  -- First extract `w_sub` from the head conjunct
                  cases l with
                  | nil => exact absurd rfl hlne
                  | cons c0 l' =>
                      cases tl with
                      | nil => cases hvc
                      | cons u0 us0 =>
                          rcases hvc with ⟨hu0, hr0, hs0, hus0⟩
                          let w_sub := c0.left ++ u0.yield ++ c0.right
                          have hws : w_sub ++ v = w' := by
                            simpa [w_sub, List.append_assoc] using hs0
                          refine ⟨w_sub, hws, ?_, ?_⟩
                          · refine ⟨hu0, hr0, rfl, ?_⟩
                            clear hlne hu0 hr0 hs0
                            induction l' generalizing us0 with
                            | nil =>
                                cases us0 with
                                | nil => trivial
                                | cons _ _ => cases hus0
                            | cons c1 l'' ihl =>
                                cases us0 with
                                | nil => cases hus0
                                | cons u1 us1 =>
                                    rcases hus0 with ⟨hu1, hr1, hs1, hus1⟩
                                    have hs1' : c1.left ++ u1.yield ++ c1.right = w_sub := by
                                      apply append_cancel_right (r := v)
                                      simpa [List.append_assoc, hws] using hs1
                                    exact ⟨hu1, hr1, hs1', ihl us1 hus1⟩
                          · intro c' u hp
                            clear hlne hu0 hr0 hs0 hus0 hws
                            generalize hl_eq : c0 :: l' = l_all at hp ⊢
                            generalize htl_eq : LCGTreeList.cons u0 us0 = tl_all at hp ⊢
                            clear hl_eq htl_eq
                            induction l_all generalizing tl_all with
                            | nil => cases hp
                            | cons cx lxs ihx =>
                                cases tl_all with
                                | nil => cases hp
                                | cons ux uxs =>
                                    cases hp with
                                    | head => exact ⟨cx, rfl, .head ..⟩
                                    | tail hp' =>
                                        rcases ihx uxs hp' with ⟨c, heq, hpc⟩
                                        exact ⟨c, heq, .tail hpc⟩
                -- Now rebuild `origCh'` by induction on `(origCs, origCh)`!
                have buildCh : ∀ (cs₀ : List (Conjunct Sym N)) (ch₀ : LCGTreeList Sym N)
                    (cs_out : List (Conjunct Sym N)) (ch_out : LCGTreeList Sym N),
                    ValidChildren G cs₀ w ch₀ →
                    (∀ c u, ChildPair cs₀ ch₀ c u → u.height ≤ n) →
                    combineBranches (leftExpandTreeChildren cs₀ ch₀) = .inr cs_out →
                    ValidChildren G cs_out w' ch_out →
                    ∃ ch_new, ValidChildren G cs₀ w' ch_new ∧
                      combineBranches (leftExpandTreeChildren cs₀ ch_new) = .inr cs_out ∧
                      ∀ c u', ChildPair cs_out ch_out c u' →
                        ∃ c₀ u₀ l₀ r₀, ChildPair cs₀ ch_new c₀ u₀ ∧
                          SubtreeOcc u₀ l₀ r₀ u' ∧ c.left = c₀.left ++ l₀ ∧
                          c.right = r₀ ++ c₀.right := by
                  intro cs₀
                  induction cs₀ with
                  | nil =>
                      intro ch₀ cs_out ch_out hvc₀ _ hcb₀ _
                      cases ch₀ with
                      | nil =>
                          simp only [leftExpandTreeChildren, combineBranches, Sum.inr.injEq] at hcb₀
                          subst hcb₀
                          exact ⟨.nil, trivial, rfl, fun c u' hp => by cases hp⟩
                      | cons _ _ => cases hvc₀
                  | cons c0 cs0 ih0 =>
                      intro ch₀ cs_out ch_out hvc₀ hht₀ hcb₀ hvc_out
                      cases ch₀ with
                      | nil => cases hvc₀
                      | cons u0 us0 =>
                          rcases hvc₀ with ⟨hu0v, hu0r, _, hus0⟩
                          simp only [leftExpandTreeChildren] at hcb₀
                          cases hcl : c0.left with
                          | nil =>
                              simp only [hcl, List.isEmpty_nil, ↓reduceIte] at hcb₀
                              cases hlu0 : leftExpandTree u0 with
                              | term _ => simp [hlu0, combineBranches] at hcb₀
                              | conj cs_u =>
                                  simp only [hlu0, combineBranches] at hcb₀
                                  cases hcb_r : combineBranches (leftExpandTreeChildren cs0 us0) with
                                  | inl _ => simp [hcb_r] at hcb₀
                                  | inr cs_rest =>
                                      simp only [hcb_r, Sum.inr.injEq] at hcb₀
                                      subst hcb₀
                                      rcases splitVC hvc_out with ⟨tl1, tl2, hvc1, hvc2, hpair_split⟩
                                      have hcsu_ne := (leftExpandTree_props hu0v).2.2 cs_u hlu0 |>.1
                                      rcases unshiftVC hcsu_ne hvc1 with
                                        ⟨w_sub, hws, hvc_u, hpair_u⟩
                                      rcases ih u0 cs_u w_sub tl1 (hht₀ c0 u0 (.head ..))
                                        hu0v hlu0 hvc_u with
                                        ⟨u0', hu0'v, hu0'r, hu0'y, hu0'lex, hu0'occ⟩
                                      rcases ih0 us0 cs_rest tl2 hus0
                                        (fun c u hp => hht₀ c u (.tail hp)) hcb_r hvc2 with
                                        ⟨us0', hus0'v, hus0'cb, hus0'occ⟩
                                      refine ⟨.cons u0' us0', ?_, ?_, ?_⟩
                                      · refine ⟨hu0'v, hu0'r.trans hu0r, ?_, hus0'v⟩
                                        rw [hcl, List.nil_append, hu0'y, hws]
                                      · simp only [leftExpandTreeChildren, hcl, List.isEmpty_nil,
                                          ↓reduceIte, hu0'lex, combineBranches, hus0'cb]
                                      · intro c u' hp
                                        rcases hpair_split c u' hp with hp1 | hp2
                                        · rcases hpair_u c u' hp1 with ⟨c_in, rfl, hp_in⟩
                                          exact ⟨c0, u0', c_in.left, c_in.right, .head ..,
                                            hu0'occ c_in u' hp_in, by simp [hcl], rfl⟩
                                        · rcases hus0'occ c u' hp2 with
                                            ⟨c1, u1, l1, r1, hp1', hocc1, hl1, hr1⟩
                                          exact ⟨c1, u1, l1, r1, .tail hp1', hocc1, hl1, hr1⟩
                          | cons a as =>
                              simp only [hcl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                                combineBranches] at hcb₀
                              cases hcb_r : combineBranches (leftExpandTreeChildren cs0 us0) with
                              | inl _ => simp [hcb_r] at hcb₀
                              | inr cs_rest =>
                                  simp only [hcb_r, Sum.inr.injEq] at hcb₀
                                  subst hcb₀
                                  cases ch_out with
                                  | nil => cases hvc_out
                                  | cons u0' tl2 =>
                                      rcases hvc_out with ⟨hu0'v, hu0'r, hu0's, hvc2⟩
                                      rcases ih0 us0 cs_rest tl2 hus0
                                        (fun c u hp => hht₀ c u (.tail hp)) hcb_r hvc2 with
                                        ⟨us0', hus0'v, hus0'cb, hus0'occ⟩
                                      refine ⟨.cons u0' us0', ⟨hu0'v, hu0'r, hu0's, hus0'v⟩, ?_, ?_⟩
                                      · simp only [leftExpandTreeChildren, hcl, List.isEmpty_cons,
                                          Bool.false_eq_true, ↓reduceIte, combineBranches, hus0'cb,
                                          List.singleton_append]
                                      · intro c u' hp
                                        cases hp with
                                        | head =>
                                            exact ⟨c0, u0', [], [], .head .., .here u0',
                                              by simp, by simp⟩
                                        | tail hp' =>
                                            rcases hus0'occ c u' hp' with
                                              ⟨c1, u1, l1, r1, hp1', hocc1, hl1, hr1⟩
                                            exact ⟨c1, u1, l1, r1, .tail hp1', hocc1, hl1, hr1⟩
                rcases buildCh origCs origCh cs_comb ch' horigCh
                  (fun c u hp => by
                    have := childPair_height_le hp
                    simp only [LCGParseTree.height] at hle; omega)
                  hcb hch' with ⟨ch_new, hch_new_v, hcb_new, hocc_new⟩
                refine ⟨.conj A origCs w' ch_new, ⟨hrule, hne, hch_new_v⟩, rfl, rfl, ?_, ?_⟩
                · simp [leftExpandTree, hcb_new, branchToRHS]
                · intro c u' hp
                  rcases hocc_new c u' hp with ⟨c₀, u₀, l₀, r₀, hp₀, hocc₀, hl₀, hr₀⟩
                  rw [hl₀, hr₀]
                  exact SubtreeOcc.step hp₀ hocc₀
  exact aux t.height t cs w' ch' (Nat.le_refl _) hv hlex hch'

/-- Finite list of non-left-recursive rules constructed in **Lemma 2** by collecting
    `leftExpandAux tbl x |N| A` across all reachable `(A, x) ∈ N × Σ^{≤ k}`. -/
noncomputable def elimLeftRecRules {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) : List (LCGRule Sym N) :=
  dedupList <|
    G.nonterms.flatMap fun A =>
      (wordsUpTo G.terminals k).filterMap fun x =>
        match leftExpandAux tbl x G.nonterms.length A with
        | some rhs =>
            @ite _ (ReachableExpandedRule G k A x rhs) (Classical.propDecidable _)
              (some ⟨A, rhs⟩) none
        | none => none

/-- Exact membership characterization of `elimLeftRecRules` for an `LL(k)` grammar `G`. -/
theorem mem_elimLeftRecRules_iff {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k : Nat} (hll : IsLLk G tbl k)
    {r : LCGRule Sym N} :
    r ∈ elimLeftRecRules G tbl k ↔
      ∃ t l r_suf sub,
        ValidTree G t ∧ t.root = G.start ∧ SubtreeOcc t l r_suf sub ∧
        sub.root = r.lhs ∧ leftExpandTree sub = r.rhs := by
  simp only [elimLeftRecRules, mem_dedupList, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨A, _, x, _, hopt⟩
    cases hlex : leftExpandAux tbl x G.nonterms.length A with
    | none => simp [hlex] at hopt
    | some rhs =>
        simp only [hlex] at hopt
        split at hopt
        · next hreach =>
            injection hopt with hr
            subst hr
            rcases hreach with ⟨t, l, r_suf, sub, hv, hroot, hocc, hsr, _, hlt⟩
            exact ⟨t, l, r_suf, sub, hv, hroot, hocc, hsr, hlt⟩
        · cases hopt
  · rintro ⟨t, l, r_suf, sub, hv, hroot, hocc, hsr, hlt⟩
    let x := firstK k (sub.yield ++ r_suf)
    have hsubv := (subtreeOcc_props hv hocc).1
    have hAmem : r.lhs ∈ G.nonterms := hsr ▸ validTree_root_mem_nonterms hsubv
    have hxmem : x ∈ wordsUpTo G.terminals k := by
      rw [mem_wordsUpTo]
      refine ⟨firstK_length_le k _, fun a ha => ?_⟩
      have hmem_suf : a ∈ sub.yield ++ r_suf := List.mem_of_mem_take ha
      have hty := validTree_yield_mem_terminals hv
      apply hty a
      rw [← (subtreeOcc_props hv hocc).2.1]
      simp only [List.mem_append] at hmem_suf ⊢
      rcases hmem_suf with h1 | h2
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h2
    have haux : leftExpandAux tbl x G.nonterms.length r.lhs = some r.rhs := by
      have hld := leftDepth_lt_nonterms hll hv hroot hocc
      have hmatch : ∀ tail u, LeftChainOcc sub tail u → tbl u.root x = some u.rootRHS := by
        intro tail u hlc
        have ho_u : SubtreeOcc t l (tail ++ r_suf) u := by
          simpa using hocc.trans (leftChainOcc_to_subtreeOcc hlc)
        have hu_y : u.yield ++ tail = sub.yield := by
          simpa using (subtreeOcc_props hsubv (leftChainOcc_to_subtreeOcc hlc)).2.1
        have hp := hll.predict t l (tail ++ r_suf) u hv hroot ho_u
        simpa [x, ← List.append_assoc, hu_y] using hp
      have heq := leftExpandAux_eq_leftExpandTree hsubv hmatch (Nat.le_of_lt hld)
      rw [hsr, hlt] at heq
      exact heq
    refine ⟨r.lhs, hAmem, x, hxmem, ?_⟩
    have hreach : ReachableExpandedRule G k r.lhs x r.rhs :=
      ⟨t, l, r_suf, sub, hv, hroot, hocc, hsr, rfl, hlt⟩
    simp only [haux, hreach, ↓reduceIte]

/-- The non-left-recursive grammar `G'` constructed in **Lemma 2**. -/
noncomputable def elimLeftRecGrammar {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) (hll : IsLLk G tbl k) :
    LCGGrammar Sym N where
  terminals := G.terminals
  terminals_nodup := G.terminals_nodup
  nonterms := G.nonterms
  nonterms_nodup := G.nonterms_nodup
  start := G.start
  start_mem := G.start_mem
  rules := elimLeftRecRules G tbl k
  rules_wf r hr := by
    rcases (mem_elimLeftRecRules_iff hll).mp hr with ⟨t, l, r_suf, sub, hv, _, hocc, hsr, hlt⟩
    have hwf := leftExpandTree_ruleWF (subtreeOcc_props hv hocc).1
    rw [hsr, hlt] at hwf
    cases r; exact hwf

/-- The `LL(k)` table for `elimLeftRecGrammar` (**Claim 6**). -/
noncomputable def elimLeftRecTable {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) : LLTable Sym N :=
  fun A x =>
    match leftExpandAux tbl x G.nonterms.length A with
    | some rhs =>
        if ⟨A, rhs⟩ ∈ elimLeftRecRules G tbl k then some rhs else none
    | none => none

/-- **Claim 3 (Lemma 2 forward direction):** Every subtree of a valid parse tree in `G` yields a
    valid parse tree in `elimLeftRecGrammar G tbl k hll`. -/
private theorem elimLeftRec_forward {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k : Nat} (hll : IsLLk G tbl k)
    {t : LCGParseTree Sym N} (hv : ValidTree G t) (hroot : t.root = G.start) :
    ∀ l r sub, SubtreeOcc t l r sub →
      ∃ t', ValidTree (elimLeftRecGrammar G tbl k hll) t' ∧
        t'.root = sub.root ∧ t'.yield = sub.yield := by
  have aux : ∀ n l r sub, sub.height ≤ n → SubtreeOcc t l r sub →
      ∃ t', ValidTree (elimLeftRecGrammar G tbl k hll) t' ∧
        t'.root = sub.root ∧ t'.yield = sub.yield := by
    intro n
    induction n with
    | zero =>
        intro l r sub hle hocc
        have hsubv := (subtreeOcc_props hv hocc).1
        have hrule_mem : ⟨sub.root, leftExpandTree sub⟩ ∈ (elimLeftRecGrammar G tbl k hll).rules :=
          (mem_elimLeftRecRules_iff hll).mpr ⟨t, l, r, sub, hv, hroot, hocc, rfl, rfl⟩
        cases sub with
        | term A y =>
            exact ⟨.term A y, hrule_mem, rfl, rfl⟩
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro l r sub hle hocc
        have hsubv := (subtreeOcc_props hv hocc).1
        have hrule_mem : ⟨sub.root, leftExpandTree sub⟩ ∈ (elimLeftRecGrammar G tbl k hll).rules :=
          (mem_elimLeftRecRules_iff hll).mpr ⟨t, l, r, sub, hv, hroot, hocc, rfl, rfl⟩
        rcases leftExpandTree_props hsubv with ⟨_, hterm, hconj⟩
        cases hlex : leftExpandTree sub with
        | term y =>
            rw [hlex] at hrule_mem
            exact ⟨.term sub.root y, hrule_mem, rfl, hterm y hlex⟩
        | conj cs =>
            rw [hlex] at hrule_mem
            rcases hconj cs hlex with ⟨hne, hcs⟩
            have hall : ∀ c ∈ cs, ∃ u', ValidTree (elimLeftRecGrammar G tbl k hll) u' ∧
                u'.root = c.nt ∧ c.left ++ u'.yield ++ c.right = sub.yield := by
              intro c hc
              rcases hcs c hc with ⟨_, child, hocc_c, hcr, hch_lt⟩
              have hocc_t : SubtreeOcc t (l ++ c.left) (c.right ++ r) child := hocc.trans hocc_c
              rcases ih (l ++ c.left) (c.right ++ r) child (by omega) hocc_t with
                ⟨u', hu'v, hu'r, hu'y⟩
              have hcy := (subtreeOcc_props hsubv hocc_c).2.1
              exact ⟨u', hu'v, hu'r.trans hcr, by rw [hu'y, hcy]⟩
            rcases validChildren_of_all hall with ⟨ch', hch'⟩
            exact ⟨.conj sub.root cs sub.yield ch', ⟨hrule_mem, hne, hch'⟩, rfl, rfl⟩
  intro l r sub hocc
  exact aux sub.height l r sub (Nat.le_refl _) hocc

/-- **Claims 4 & 5 (Lemma 2 backward correspondence):** Every valid parse tree `t'` in
    `elimLeftRecGrammar` maps to a valid parse tree `t` in `G` with the same root and yield such
    that every subtree `sub'` of `t'` at `(l, r)` corresponds to a subtree `sub` of `t` at `(l, r)`
    with `sub.root = sub'.root`, `sub.yield = sub'.yield`, and `leftExpandTree sub = sub'.rootRHS`. -/
private theorem elimLeftRec_backward {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} {k : Nat} (hll : IsLLk G tbl k)
    {t' : LCGParseTree Sym N} (hv' : ValidTree (elimLeftRecGrammar G tbl k hll) t') :
    ∃ t, ValidTree G t ∧ t.root = t'.root ∧ t.yield = t'.yield ∧
      ∀ l r sub', SubtreeOcc t' l r sub' →
        ∃ sub, SubtreeOcc t l r sub ∧ sub.root = sub'.root ∧
          sub.yield = sub'.yield ∧ leftExpandTree sub = sub'.rootRHS := by
  have aux : ∀ n (t' : LCGParseTree Sym N), t'.height ≤ n →
      ValidTree (elimLeftRecGrammar G tbl k hll) t' →
      ∃ t, ValidTree G t ∧ t.root = t'.root ∧ t.yield = t'.yield ∧
        ∀ l r sub', SubtreeOcc t' l r sub' →
          ∃ sub, SubtreeOcc t l r sub ∧ sub.root = sub'.root ∧
            sub.yield = sub'.yield ∧ leftExpandTree sub = sub'.rootRHS := by
    intro n
    induction n with
    | zero =>
        intro t' hle hv'
        cases t' with
        | term A y =>
            rcases (mem_elimLeftRecRules_iff hll).mp hv' with
              ⟨t_w, l_w, r_w, sub_w, hv_w, _, hocc_w, hsr_w, hlt_w⟩
            have hsub_v := (subtreeOcc_props hv_w hocc_w).1
            have hy : y = sub_w.yield := (leftExpandTree_props hsub_v).2.1 y hlt_w
            refine ⟨sub_w, hsub_v, hsr_w, hy.symm, fun l r sub' hocc' => ?_⟩
            cases hocc' with
            | here => exact ⟨sub_w, .here sub_w, hsr_w, hy.symm, hlt_w⟩
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro t' hle hv'
        cases t' with
        | term A y =>
            rcases (mem_elimLeftRecRules_iff hll).mp hv' with
              ⟨t_w, l_w, r_w, sub_w, hv_w, _, hocc_w, hsr_w, hlt_w⟩
            have hsub_v := (subtreeOcc_props hv_w hocc_w).1
            have hy : y = sub_w.yield := (leftExpandTree_props hsub_v).2.1 y hlt_w
            refine ⟨sub_w, hsub_v, hsr_w, hy.symm, fun l r sub' hocc' => ?_⟩
            cases hocc' with
            | here => exact ⟨sub_w, .here sub_w, hsr_w, hy.symm, hlt_w⟩
        | conj A cs w ch' =>
            rcases hv' with ⟨hrule', hne', hch'⟩
            rcases (mem_elimLeftRecRules_iff hll).mp hrule' with
              ⟨t_w, l_w, r_w, sub_w, hv_w, _, hocc_w, hsr_w, hlt_w⟩
            have hsub_w_v := (subtreeOcc_props hv_w hocc_w).1
            -- Convert each child of `ch'` inductively to a `G`-tree with subtree correspondence
            have buildCh : ∀ cs₀ ch₀', ValidChildren (elimLeftRecGrammar G tbl k hll) cs₀ w ch₀' →
                (∀ c u', ChildPair cs₀ ch₀' c u' → u'.height ≤ n) →
                ∃ ch₀, ValidChildren G cs₀ w ch₀ ∧
                  ∀ c u', ChildPair cs₀ ch₀' c u' →
                    ∃ u, ChildPair cs₀ ch₀ c u ∧ u.root = u'.root ∧ u.yield = u'.yield ∧
                      ∀ l r sub', SubtreeOcc u' l r sub' →
                        ∃ sub, SubtreeOcc u l r sub ∧ sub.root = sub'.root ∧
                          sub.yield = sub'.yield ∧ leftExpandTree sub = sub'.rootRHS := by
              intro cs₀
              induction cs₀ with
              | nil =>
                  intro ch₀' hvc₀ _
                  cases ch₀' with
                  | nil => exact ⟨.nil, trivial, fun _ _ hp => by cases hp⟩
                  | cons _ _ => cases hvc₀
              | cons c0 cs0 ih0 =>
                  intro ch₀' hvc₀ hht₀
                  cases ch₀' with
                  | nil => cases hvc₀
                  | cons u0' us0' =>
                      rcases hvc₀ with ⟨hu0'v, hu0'r, hu0's, hus0'⟩
                      rcases ih u0' (hht₀ c0 u0' (.head ..)) hu0'v with
                        ⟨u0, hu0v, hu0r, hu0y, hu0occ⟩
                      rcases ih0 us0' hus0' (fun c u hp => hht₀ c u (.tail hp)) with
                        ⟨us0, hus0v, hus0pair⟩
                      refine ⟨.cons u0 us0, ⟨hu0v, hu0r.trans hu0'r, by rw [hu0y, hu0's], hus0v⟩, ?_⟩
                      intro c u' hp
                      cases hp with
                      | head => exact ⟨u0, .head .., hu0r, hu0y, hu0occ⟩
                      | tail hp' =>
                          rcases hus0pair c u' hp' with ⟨u, hpu, hur, huy, huocc⟩
                          exact ⟨u, .tail hpu, hur, huy, huocc⟩
            rcases buildCh cs ch' hch' (fun c u' hp => by
              have := childPair_height_le hp
              simp only [LCGParseTree.height] at hle; omega) with ⟨ch_G, hch_G_v, hch_map⟩
            rcases graft_left_skeleton hsub_w_v hlt_w hch_G_v with
              ⟨t_new, ht_new_v, ht_new_r, ht_new_y, ht_new_lex, ht_new_occ⟩
            refine ⟨t_new, ht_new_v, ht_new_r.trans hsr_w, ht_new_y, fun l r sub' hocc' => ?_⟩
            cases hocc' with
            | here =>
                exact ⟨t_new, .here t_new, ht_new_r.trans hsr_w, ht_new_y, ht_new_lex⟩
            | step hp' hocc_c =>
                rename_i c_i child_i l_i r_i
                rcases hch_map c_i child_i hp' with ⟨u_i, hpu_i, _, _, hu_i_occ⟩
                rcases hu_i_occ l_i r_i sub' hocc_c with ⟨sub, hsub_u, hsubr, hsuby, hsublex⟩
                exact ⟨sub, (ht_new_occ c_i u_i hpu_i).trans hsub_u, hsubr, hsuby, hsublex⟩
  exact aux t'.height t' (Nat.le_refl _) hv'

/-- **Lemma 2 (Olkhovsky–Okhotin 2021, Claims 1–6):** Every `LL(k)` linear conjunctive grammar
    admits an equivalent `LL(k)` linear conjunctive grammar over the same terminals and
    nonterminals with no left-recursive rules. -/
theorem olkhovsky21_elim_left_rec {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) (hll : IsLLk G tbl k) :
    let G' := elimLeftRecGrammar G tbl k hll
    NoLeftRec G' ∧
    IsLLk G' (elimLeftRecTable G tbl k) k ∧
    ∀ w, InLang G' w ↔ InLang G w := by
  intro G'
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    rcases (mem_elimLeftRecRules_iff hll).mp hr with ⟨t, l, r_suf, sub, hv, _, hocc, _, hlt⟩
    rw [← hlt]
    exact (leftExpandTree_props (subtreeOcc_props hv hocc).1).1
  · refine ⟨?_, ?_⟩
    · intro A x rhs h
      simp only [elimLeftRecTable] at h
      cases haux : leftExpandAux tbl x G.nonterms.length A with
      | none => simp [haux] at h
      | some rhs₀ =>
          simp only [haux] at h
          split at h
          · next hmem =>
              injection h with heq; subst heq; exact hmem
          · cases h
    · intro t' l r sub' hv' hroot' hocc'
      rcases elimLeftRec_backward hll hv' with ⟨t, hv, hrt, _, hmap⟩
      rcases hmap l r sub' hocc' with ⟨sub, hocc, hsr, hsy, hlex⟩
      have hsubv := (subtreeOcc_props hv hocc).1
      have hld := leftDepth_lt_nonterms hll hv (hrt.trans hroot') hocc
      let x := firstK k (sub'.yield ++ r)
      have hmatch : ∀ tail u, LeftChainOcc sub tail u → tbl u.root x = some u.rootRHS := by
        intro tail u hlc
        have ho_u : SubtreeOcc t l (tail ++ r) u := by
          simpa using hocc.trans (leftChainOcc_to_subtreeOcc hlc)
        have hu_y : u.yield ++ tail = sub.yield := by
          simpa using (subtreeOcc_props hsubv (leftChainOcc_to_subtreeOcc hlc)).2.1
        have hp := hll.predict t l (tail ++ r) u hv (hrt.trans hroot') ho_u
        simpa [x, ← List.append_assoc, hu_y, hsy] using hp
      have haux := leftExpandAux_eq_leftExpandTree hsubv hmatch (Nat.le_of_lt hld)
      rw [hsr, hlex] at haux
      have hrule_mem : ⟨sub'.root, sub'.rootRHS⟩ ∈ elimLeftRecRules G tbl k := by
        have hsv' := (subtreeOcc_props hv' hocc').1
        cases sub' with
        | term _ _ => exact hsv'
        | conj _ _ _ _ => exact hsv'.1
      simp only [elimLeftRecTable, show firstK k (sub'.yield ++ r) = x from rfl, haux, hrule_mem,
        ↓reduceIte]
  · intro w
    simp only [InLang, lcgDerives_iff_exists_tree]
    constructor
    · rintro ⟨t', hv', hrt', hy'⟩
      rcases elimLeftRec_backward hll hv' with ⟨t, hv, hrt, hy, _⟩
      exact ⟨t, hv, hrt.trans hrt', hy.trans hy'⟩
    · rintro ⟨t, hv, hrt, hy⟩
      rcases elimLeftRec_forward hll hv hrt [] [] t (.here t) with ⟨t', hv', hrt', hy'⟩
      exact ⟨t', hv', hrt'.trans hrt, hy'.trans hy⟩

/-! ## Section 5: Lemma 3 (Canonical Finite-Nonterminal Prefix Alignment) -/

/-- Nonterminal type for **Lemma 3**: either an original nonterminal `orig A` or a canonical
    suffix nonterminal `suf u B v` (`u ≠ []`) representing the tail of a split conjunct `a u B v`. -/
inductive SplitNT (Sym N : Type) : Type where
  | orig (A : N) : SplitNT Sym N
  | suf (u : List Sym) (B : N) (v : List Sym) : SplitNT Sym N
  deriving DecidableEq, Repr

/-- Decidable check that a nonterminal RHS has no left-recursive conjuncts and all conjuncts share
    the same first terminal symbol (dropping dead contradictory-head rules cleanly). -/
def isConsistentNonLeftRecRHS {Sym N : Type} [DecidableEq Sym] : LCGRHS Sym N → Bool
  | .term _ => true
  | .conj [] => false
  | .conj (c₀ :: cs) =>
      match c₀.left with
      | [] => false
      | a :: _ => cs.all fun c =>
          match c.left with
          | b :: _ => b == a
          | [] => false

/-- Transform one conjunct `(a :: u, B, v)` into an aligned single-symbol conjunct over `SplitNT`. -/
def alignConjunct {Sym N : Type} (c : Conjunct Sym N) : Conjunct Sym (SplitNT Sym N) :=
  match c.left with
  | [] => ⟨[], .orig c.nt, c.right⟩
  | [a] => ⟨[a], .orig c.nt, c.right⟩
  | a :: b :: u => ⟨[a], .suf (b :: u) c.nt c.right, []⟩

/-- Transform a rule RHS over `N` into an aligned RHS over `SplitNT`. -/
def alignRHS {Sym N : Type} : LCGRHS Sym N → LCGRHS Sym (SplitNT Sym N)
  | .term y => .term y
  | .conj cs => .conj (cs.map alignConjunct)

/-- The single deterministic aligned rule RHS for a suffix nonterminal `.suf (b :: u) B v`. -/
def sufRHS {Sym N : Type} (u : List Sym) (B : N) (v : List Sym) : LCGRHS Sym (SplitNT Sym N) :=
  match u with
  | [] => .term []
  | [b] => .conj [⟨[b], .orig B, v⟩]
  | b :: c :: rest => .conj [⟨[b], .suf (c :: rest) B v, []⟩]

/-- Finite list of suffix nonterminals reachable by splitting rules of `G`. -/
def splitSufNonterms {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) : List (SplitNT Sym N) :=
  dedupList <|
    G.rules.flatMap fun r =>
      if isConsistentNonLeftRecRHS r.rhs then
        match r.rhs with
        | .term _ => []
        | .conj cs =>
            cs.flatMap fun c =>
              (properNonemptySuffixes c.left).map fun u => .suf u c.nt c.right
      else []

/-- Finite nonterminal list for `splitPrefixGrammar`. -/
def splitPrefixNonterms {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) : List (SplitNT Sym N) :=
  dedupList (G.nonterms.map .orig ++ splitSufNonterms G)

/-- Finite rule list for `splitPrefixGrammar`. -/
def splitPrefixRules {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) : List (LCGRule Sym (SplitNT Sym N)) :=
  let origRules :=
    G.rules.filterMap fun r =>
      if isConsistentNonLeftRecRHS r.rhs then some ⟨.orig r.lhs, alignRHS r.rhs⟩ else none
  let sufRules :=
    (splitSufNonterms G).map fun nt =>
      match nt with
      | .orig A => ⟨.orig A, .term []⟩
      | .suf u B v => ⟨.suf u B v, sufRHS u B v⟩
  origRules ++ sufRules

/-- Helper: every suffix nonterminal `.suf u B v` in `splitSufNonterms G` has `u ≠ []`,
    `B ∈ G.nonterms`, and all symbols of `u` and `v` in `G.terminals`. -/
private theorem splitSufNonterms_props {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {nt : SplitNT Sym N} (h : nt ∈ splitSufNonterms G) :
    ∃ u B v, nt = .suf u B v ∧ u ≠ [] ∧ B ∈ G.nonterms ∧
      (∀ a ∈ u, a ∈ G.terminals) ∧ (∀ a ∈ v, a ∈ G.terminals) ∧
      (∀ b u', u = b :: u' → u' ≠ [] → SplitNT.suf u' B v ∈ splitSufNonterms G) := by
  simp only [splitSufNonterms, mem_dedupList, List.mem_flatMap] at h
  rcases h with ⟨r, hr, hrest⟩
  split at hrest
  · next hcons =>
      cases hrhs : r.rhs with
      | term _ => simp [hrhs] at hrest
      | conj cs =>
          simp only [hrhs, List.mem_flatMap, List.mem_map] at hrest
          rcases hrest with ⟨c, hc, u, hu, rfl⟩
          have hwf := (G.rules_wf r hr).2
          rw [hrhs] at hwf
          have hcwf := hwf.2 c hc
          rcases mem_properNonemptySuffixes.mp hu with ⟨hne, p, hpne, hp⟩
          refine ⟨u, c.nt, c.right, rfl, hne, hcwf.1, ?_, hcwf.2.2, ?_⟩
          · intro a ha
            apply hcwf.2.1 a
            rw [← hp]; simp [ha]
          · intro b u' hu' hu'ne
            simp only [splitSufNonterms, mem_dedupList, List.mem_flatMap]
            refine ⟨r, hr, ?_⟩
            rw [hcons]; simp only [↓reduceIte, hrhs, List.mem_flatMap, List.mem_map]
            refine ⟨c, hc, u', ?_, rfl⟩
            rw [mem_properNonemptySuffixes]
            exact ⟨hu'ne, p ++ [b], by simp, by simp [List.append_assoc, ← hu', hp]⟩
  · cases hrest

/-- The aligned linear conjunctive grammar constructed in **Lemma 3** from a non-left-recursive
    grammar `G`. -/
def splitPrefixGrammar {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) : LCGGrammar Sym (SplitNT Sym N) where
  terminals := G.terminals
  terminals_nodup := G.terminals_nodup
  nonterms := splitPrefixNonterms G
  nonterms_nodup := nodup_dedupList _
  start := .orig G.start
  start_mem := by
    simp only [splitPrefixNonterms, mem_dedupList, List.mem_append, List.mem_map]
    exact Or.inl ⟨G.start, G.start_mem, rfl⟩
  rules := splitPrefixRules G
  rules_wf r hr := by
    simp only [splitPrefixRules, List.mem_append, List.mem_filterMap, List.mem_map] at hr
    rcases hr with ⟨r0, hr0, hopt⟩ | ⟨nt, hnt, rfl⟩
    · split at hopt
      · next hcons =>
          injection hopt with heq; subst heq
          have hwf0 := G.rules_wf r0 hr0
          refine ⟨by simp [splitPrefixNonterms, mem_dedupList, hwf0.1], ?_⟩
          cases hrhs : r0.rhs with
          | term y =>
              unfold RuleWF at hwf0
              rw [hrhs] at hwf0
              exact hwf0.2
          | conj cs =>
              unfold RuleWF at hwf0
              rw [hrhs] at hwf0 hcons
              refine ⟨by simp [hwf0.2.1], fun c' hc' => ?_⟩
              rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
              have hcwf := hwf0.2.2 c hc
              simp only [alignConjunct]
              cases hcl : c.left with
              | nil =>
                  cases cs with
                  | nil => cases hc
                  | cons c0 cs' =>
                      rcases List.mem_cons.mp hc with rfl | hmem
                      · simp [isConsistentNonLeftRecRHS, hcl] at hcons
                      · simp only [isConsistentNonLeftRecRHS] at hcons
                        cases hcl0 : c0.left with
                        | nil => simp [hcl0] at hcons
                        | cons a0 as0 =>
                            simp only [hcl0, List.all_eq_true] at hcons
                            have h1 := hcons c hmem
                            simp [hcl] at h1
              | cons a u =>
                  cases u with
                  | nil =>
                      refine ⟨by simp [splitPrefixNonterms, mem_dedupList, hcwf.1],
                        (fun x hx => by
                          rcases List.mem_singleton.mp hx with rfl
                          exact hcwf.2.1 x (by simp [hcl])),
                        hcwf.2.2⟩
                  | cons b u' =>
                      have hsuf_mem : SplitNT.suf (b :: u') c.nt c.right ∈ splitSufNonterms G := by
                        simp only [splitSufNonterms, mem_dedupList, List.mem_flatMap]
                        refine ⟨r0, hr0, ?_⟩
                        simp only [hrhs, hcons, ↓reduceIte, List.mem_flatMap, List.mem_map]
                        refine ⟨c, hc, b :: u', ?_, rfl⟩
                        rw [mem_properNonemptySuffixes]
                        exact ⟨List.cons_ne_nil b u', [a], List.cons_ne_nil a [], by simp [hcl]⟩
                      refine ⟨by simp [splitPrefixNonterms, mem_dedupList, hsuf_mem],
                        (fun x hx => by
                          rcases List.mem_singleton.mp hx with rfl
                          exact hcwf.2.1 x (by simp [hcl])),
                        (fun _ h => by cases h)⟩
      · cases hopt
    · rcases splitSufNonterms_props hnt with ⟨u, B, v, rfl, hne, hB, hu, hv, hnext⟩
      refine ⟨by simp [splitPrefixNonterms, mem_dedupList, hnt], ?_⟩
      cases u with
      | nil => exact absurd rfl hne
      | cons b u' =>
          cases u' with
          | nil =>
              refine ⟨by simp, fun c hc => ?_⟩
              simp only [List.mem_singleton] at hc; subst hc
              exact ⟨by simp [splitPrefixNonterms, mem_dedupList, hB],
                (fun x hx => by
                  rcases List.mem_singleton.mp hx with rfl
                  exact hu x (List.mem_cons_self ..)), hv⟩
          | cons c rest =>
              have hnext_mem := hnext b (c :: rest) rfl (List.cons_ne_nil c rest)
              refine ⟨by simp, fun c' hc' => ?_⟩
              simp only [List.mem_singleton] at hc'; subst hc'
              exact ⟨by simp [splitPrefixNonterms, mem_dedupList, hnext_mem],
                (fun x hx => by
                  rcases List.mem_singleton.mp hx with rfl
                  exact hu x (List.mem_cons_self ..)),
                (fun _ h => by cases h)⟩

/-- `splitPrefixGrammar G` is always aligned (`Definition 5`). -/
theorem splitPrefixGrammar_aligned {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) : IsAligned (splitPrefixGrammar G) := by
  intro r hr
  simp only [splitPrefixGrammar, splitPrefixRules, List.mem_append, List.mem_filterMap,
    List.mem_map] at hr
  rcases hr with ⟨r0, _, hopt⟩ | ⟨nt, hnt, rfl⟩
  · split at hopt
    · next hcons =>
        injection hopt with heq; subst heq
        cases hrhs : r0.rhs with
        | term _ => trivial
        | conj cs =>
            rw [hrhs] at hcons
            cases cs with
            | nil => simp [isConsistentNonLeftRecRHS] at hcons
            | cons c0 cs' =>
                simp only [isConsistentNonLeftRecRHS] at hcons
                cases hcl0 : c0.left with
                | nil => simp [hcl0] at hcons
                | cons a0 u0 =>
                    simp only [hcl0, List.all_eq_true] at hcons
                    refine ⟨by simp, a0, fun c' hc' => ?_⟩
                    rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
                    rcases List.mem_cons.mp hc with rfl | hmem
                    · simp only [alignConjunct, hcl0]
                      cases u0 <;> rfl
                    · have h1 := hcons c hmem
                      cases hcl : c.left with
                      | nil => simp [hcl] at h1
                      | cons b u =>
                          simp only [hcl, beq_iff_eq] at h1
                          subst h1
                          simp only [alignConjunct, hcl]
                          cases u <;> rfl
    · cases hopt
  · rcases splitSufNonterms_props hnt with ⟨u, B, v, rfl, hne, _⟩
    cases u with
    | nil => exact absurd rfl hne
    | cons b u' =>
        cases u' with
        | nil => exact ⟨by simp, b, fun c hc => by simp at hc; subst hc; rfl⟩
        | cons c rest =>
            exact ⟨by simp, b, fun c' hc' => by simp at hc'; subst hc'; rfl⟩

/-- Predictive `LL(k)` table for `splitPrefixGrammar G`. -/
def splitPrefixTable {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) : LLTable Sym (SplitNT Sym N) :=
  fun nt x =>
    match nt with
    | .orig A =>
        match tbl A x with
        | some rhs =>
            if isConsistentNonLeftRecRHS rhs then some (alignRHS rhs) else none
        | none => none
    | .suf u B v =>
        if SplitNT.suf u B v ∈ splitSufNonterms G then some (sufRHS u B v) else none

/-- Any nonterminal rule used in a valid parse tree of a non-left-recursive grammar satisfies
    `isConsistentNonLeftRecRHS`. -/
private theorem isConsistentNonLeftRecRHS_of_valid {Sym N : Type} [DecidableEq Sym]
    {G : LCGGrammar Sym N} (hnlr : NoLeftRec G) {A : N} {cs : List (Conjunct Sym N)}
    {w : List Sym} {ch : LCGTreeList Sym N} (hv : ValidTree G (.conj A cs w ch)) :
    isConsistentNonLeftRecRHS (.conj cs) = true := by
  rcases hv with ⟨hrule, hne, hch⟩
  have hnl := hnlr _ hrule
  cases cs with
  | nil => exact absurd rfl hne
  | cons c0 cs' =>
      cases ch with
      | nil => cases hch
      | cons t0 ts0 =>
          rcases hch with ⟨_, _, hs0, hts0⟩
          cases hcl0 : c0.left with
          | nil => exact absurd ⟨c0, List.mem_cons_self .., hcl0⟩ hnl
          | cons a0 u0 =>
              simp only [isConsistentNonLeftRecRHS, hcl0, List.all_eq_true]
              intro c hc
              have hne_c : c.left ≠ [] := fun h0 =>
                hnl ⟨c, List.mem_cons_of_mem c0 hc, h0⟩
              rcases exists_childPair_of_mem hts0 hc with ⟨t, hp⟩
              have hsc := (validChildren_childPair hts0 hp).2.2.1
              cases hcl : c.left with
              | nil => exact absurd hcl hne_c
              | cons b u =>
                  rw [hcl, List.cons_append, List.cons_append] at hsc
                  rw [hcl0, List.cons_append, List.cons_append] at hs0
                  have heq := hsc.trans hs0.symm
                  injection heq with hab _
                  simp [hab]

/-- Helper expanding a single prefix `u ≠ []` into a chain of `.suf` nodes in `splitPrefixGrammar`. -/
private theorem expand_suf_chain {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {u v : List Sym} {B : N} {t_B : LCGParseTree Sym (SplitNT Sym N)}
    (hu : u ≠ []) (hmem : SplitNT.suf u B v ∈ splitSufNonterms G)
    (htB : ValidTree (splitPrefixGrammar G) t_B) (hrB : t_B.root = .orig B) :
    ∃ t_s, ValidTree (splitPrefixGrammar G) t_s ∧
      t_s.root = .suf u B v ∧ t_s.yield = u ++ t_B.yield ++ v := by
  induction u with
  | nil => exact absurd rfl hu
  | cons b u' ih =>
      have hrule : ⟨.suf (b :: u') B v, sufRHS (b :: u') B v⟩ ∈ (splitPrefixGrammar G).rules := by
        simp only [splitPrefixGrammar, splitPrefixRules, List.mem_append, List.mem_map]
        exact Or.inr ⟨.suf (b :: u') B v, hmem, rfl⟩
      cases u' with
      | nil =>
          refine ⟨.conj (.suf [b] B v) [⟨[b], .orig B, v⟩] ([b] ++ t_B.yield ++ v)
            (.cons t_B .nil), ⟨hrule, by simp, htB, hrB, rfl, trivial⟩, rfl, rfl⟩
      | cons c rest =>
          rcases splitSufNonterms_props hmem with ⟨u₀, B₀, v₀, heq, _, _, _, _, hnext0⟩
          injection heq with hu0 hB0 hv0
          subst hu0; subst hB0; subst hv0
          have hnext := hnext0 b (c :: rest) rfl (List.cons_ne_nil c rest)
          rcases ih (List.cons_ne_nil c rest) hnext with ⟨t_sub, hv_sub, hr_sub, hy_sub⟩
          refine ⟨.conj (.suf (b :: c :: rest) B v) [⟨[b], .suf (c :: rest) B v, []⟩]
            ((b :: c :: rest) ++ t_B.yield ++ v) (.cons t_sub .nil),
            ⟨hrule, by simp, hv_sub, hr_sub, by simp [hy_sub], trivial⟩, rfl, rfl⟩

/-- Forward map for Lemma 3: every valid parse tree in `G` (with `NoLeftRec G`) lifts to a valid
    parse tree in `splitPrefixGrammar G`. -/
private theorem splitPrefix_forward {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} (hnlr : NoLeftRec G) {t : LCGParseTree Sym N} (hv : ValidTree G t) :
    ∃ t', ValidTree (splitPrefixGrammar G) t' ∧ t'.root = .orig t.root ∧ t'.yield = t.yield := by
  have aux : ∀ n (t : LCGParseTree Sym N), t.height ≤ n → ValidTree G t →
      ∃ t', ValidTree (splitPrefixGrammar G) t' ∧ t'.root = .orig t.root ∧ t'.yield = t.yield := by
    intro n
    induction n with
    | zero =>
        intro t hle hv
        cases t with
        | term A y =>
            have hrule' : ⟨.orig A, .term y⟩ ∈ (splitPrefixGrammar G).rules := by
              simp only [splitPrefixGrammar, splitPrefixRules, List.mem_append, List.mem_filterMap]
              exact Or.inl ⟨⟨A, .term y⟩, hv, by simp [isConsistentNonLeftRecRHS, alignRHS]⟩
            exact ⟨.term (.orig A) y, hrule', rfl, rfl⟩
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro t hle hv
        cases t with
        | term A y =>
            have hrule' : ⟨.orig A, .term y⟩ ∈ (splitPrefixGrammar G).rules := by
              simp only [splitPrefixGrammar, splitPrefixRules, List.mem_append, List.mem_filterMap]
              exact Or.inl ⟨⟨A, .term y⟩, hv, by simp [isConsistentNonLeftRecRHS, alignRHS]⟩
            exact ⟨.term (.orig A) y, hrule', rfl, rfl⟩
        | conj A cs w ch =>
            have hcons := isConsistentNonLeftRecRHS_of_valid hnlr hv
            rcases hv with ⟨hrule, hne, hch⟩
            have hrule' : ⟨.orig A, alignRHS (.conj cs)⟩ ∈ (splitPrefixGrammar G).rules := by
              simp only [splitPrefixGrammar, splitPrefixRules, List.mem_append, List.mem_filterMap]
              exact Or.inl ⟨⟨A, .conj cs⟩, hrule, by simp [hcons]⟩
            have hall : ∀ c' ∈ cs.map alignConjunct,
                ∃ t', ValidTree (splitPrefixGrammar G) t' ∧ t'.root = c'.nt ∧
                  c'.left ++ t'.yield ++ c'.right = w := by
              intro c' hc'
              rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
              rcases exists_childPair_of_mem hch hc with ⟨u, hp⟩
              rcases validChildren_childPair hch hp with ⟨huv, hur, hus, _⟩
              have huh : u.height ≤ n := by
                have := childPair_height_le hp
                simp only [LCGParseTree.height] at hle; omega
              rcases ih u huh huv with ⟨u', hu'v, hu'r, hu'y⟩
              have hcl_ne : c.left ≠ [] := fun h0 => hnlr _ hrule ⟨c, hc, h0⟩
              cases hcl : c.left with
              | nil => exact absurd hcl hcl_ne
              | cons a rest =>
                  cases rest with
                  | nil =>
                      refine ⟨u', hu'v, by simp [alignConjunct, hcl, hu'r, hur], ?_⟩
                      simp only [alignConjunct, hcl, hu'y]
                      rw [← hcl]; exact hus
                  | cons b tail =>
                      have hsuf_mem : SplitNT.suf (b :: tail) c.nt c.right ∈ splitSufNonterms G := by
                        simp only [splitSufNonterms, mem_dedupList, List.mem_flatMap]
                        refine ⟨⟨A, .conj cs⟩, hrule, ?_⟩
                        simp only [hcons, ↓reduceIte, List.mem_flatMap, List.mem_map]
                        refine ⟨c, hc, b :: tail, ?_, rfl⟩
                        rw [mem_properNonemptySuffixes]
                        exact ⟨List.cons_ne_nil b tail, [a], List.cons_ne_nil a [], by simp [hcl]⟩
                      rcases expand_suf_chain (List.cons_ne_nil b tail) hsuf_mem hu'v
                        (hu'r.trans (congrArg SplitNT.orig hur)) with ⟨t_s, htsv, htsr, htsy⟩
                      refine ⟨t_s, htsv, by simp [alignConjunct, hcl, htsr], ?_⟩
                      simp only [alignConjunct, hcl, htsy, List.append_nil, hu'y]
                      rw [← hus, hcl]; simp [List.append_assoc]
            rcases validChildren_of_all hall with ⟨ch', hch'⟩
            exact ⟨.conj (.orig A) (cs.map alignConjunct) w ch',
              ⟨hrule', by simp [hne], hch'⟩, rfl, rfl⟩
  exact aux t.height t (Nat.le_refl _) hv

/-- Every valid parse tree rooted at `.suf u B v` in `splitPrefixGrammar G` unrolls uniquely to a
    valid `.orig B`-subtree at left-offset `u` and right-offset `v`. -/
private theorem unroll_suf_tree {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {t' : LCGParseTree Sym (SplitNT Sym N)} {u v : List Sym} {B : N}
    (hv' : ValidTree (splitPrefixGrammar G) t') (hr' : t'.root = .suf u B v) :
    ∃ t_B, SubtreeOcc t' u v t_B ∧ t_B.root = .orig B ∧
      t_B.height < t'.height ∧
      ∀ l r sub', SubtreeOcc t' l r sub' →
        (∃ A, sub'.root = .orig A) →
        ∃ l' r', SubtreeOcc t_B l' r' sub' ∧ l = u ++ l' ∧ r = r' ++ v := by
  have aux : ∀ (u : List Sym) (t' : LCGParseTree Sym (SplitNT Sym N)),
      ValidTree (splitPrefixGrammar G) t' → t'.root = .suf u B v →
      ∃ t_B, SubtreeOcc t' u v t_B ∧ t_B.root = .orig B ∧
        t_B.height < t'.height ∧
        ∀ l r sub', SubtreeOcc t' l r sub' →
          (∃ A, sub'.root = .orig A) →
          ∃ l' r', SubtreeOcc t_B l' r' sub' ∧ l = u ++ l' ∧ r = r' ++ v := by
    intro u
    induction u with
    | nil =>
        intro t' hv' hr'
        have hmem := validTree_root_mem_nonterms hv'
        rw [hr'] at hmem
        simp only [splitPrefixGrammar, splitPrefixNonterms, mem_dedupList, List.mem_append,
          List.mem_map] at hmem
        rcases hmem with ⟨_, _, h⟩ | hnt
        · cases h
        · rcases splitSufNonterms_props hnt with ⟨u', B', v', heq, hne, _⟩
          injection heq with hu _ _; exact absurd hu.symm hne
    | cons b u' ih =>
        intro t' hv' hr'
        have hrule_mem : ⟨.suf (b :: u') B v, t'.rootRHS⟩ ∈ (splitPrefixGrammar G).rules := by
          cases t' with
          | term _ _ => simp only [LCGParseTree.root] at hr'; rw [hr'] at hv'; exact hv'
          | conj _ _ _ _ => simp only [LCGParseTree.root] at hr'; rw [hr'] at hv'; exact hv'.1
        have hrhs_eq : t'.rootRHS = sufRHS (b :: u') B v := by
          simp only [splitPrefixGrammar, splitPrefixRules, List.mem_append, List.mem_filterMap,
            List.mem_map] at hrule_mem
          rcases hrule_mem with ⟨r0, _, hopt⟩ | ⟨nt, hnt, heq⟩
          · split at hopt
            · injection hopt with h1; cases h1
            · cases hopt
          · rcases splitSufNonterms_props hnt with ⟨u1, B1, v1, rfl, _⟩
            injection heq with h1 h2
            injection h1 with hu1 hB1 hv1
            subst hu1; subst hB1; subst hv1
            exact h2.symm
        cases t' with
        | term _ _ =>
            cases u' <;> simp [LCGParseTree.rootRHS, sufRHS] at hrhs_eq
        | conj lhs cs w ch =>
            simp only [LCGParseTree.root] at hr'; subst hr'
            simp only [LCGParseTree.rootRHS] at hrhs_eq
            cases u' with
            | nil =>
                simp only [sufRHS, LCGRHS.conj.injEq] at hrhs_eq; subst hrhs_eq
                rcases hv' with ⟨_, _, hch⟩
                cases ch with
                | nil => cases hch
                | cons t_B ts =>
                    cases ts with
                    | cons _ _ => cases hch.2.2.2
                    | nil =>
                        refine ⟨t_B, ?_, hch.2.1, ?_, ?_⟩
                        · simpa using SubtreeOcc.step (.head ..) (.here t_B)
                        · simp [LCGParseTree.height, LCGTreeList.maxHeight]
                        · intro l r sub' hocc horig
                          cases hocc with
                          | here => rcases horig with ⟨_, h⟩; cases h
                          | step hp hsub =>
                              rename_i _ _ _ _ l_i r_i
                              cases hp with
                              | head => exact ⟨l_i, r_i, hsub, rfl, rfl⟩
                              | tail hp' => cases hp'
            | cons c rest =>
                simp only [sufRHS, LCGRHS.conj.injEq] at hrhs_eq; subst hrhs_eq
                rcases hv' with ⟨_, _, hch⟩
                cases ch with
                | nil => cases hch
                | cons t_next ts =>
                    cases ts with
                    | cons _ _ => cases hch.2.2.2
                    | nil =>
                        rcases ih t_next hch.1 hch.2.1 with ⟨t_B, hocc_B, hr_B, hh_B, horig_B⟩
                        refine ⟨t_B, ?_, hr_B, ?_, ?_⟩
                        · have hs := SubtreeOcc.step (A := SplitNT.suf (b :: c :: rest) B v)
                            (w := w) (.head ⟨[b], .suf (c :: rest) B v, []⟩ [] t_next .nil) hocc_B
                          simpa using hs
                        · simp only [LCGParseTree.height, LCGTreeList.maxHeight, Nat.max_zero]
                          omega
                        · intro l r sub' hocc horig
                          cases hocc with
                          | here => rcases horig with ⟨_, h⟩; cases h
                          | step hp hsub =>
                              cases hp with
                              | head =>
                                  rcases horig_B _ _ sub' hsub horig with ⟨l', r', ho', hl', hr'⟩
                                  exact ⟨l', r', ho', by simp [hl'], by simp [hr']⟩
                              | tail hp' => cases hp'
  exact aux u t' hv' hr'

/-- Backward map for Lemma 3: every valid parse tree `t'` rooted at `.orig A` in
    `splitPrefixGrammar G` collapses to a valid parse tree `t` in `G` preserving yield and
    mapping every `.orig`-subtree faithfully at the same `(l, r)`. -/
private theorem splitPrefix_backward {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {t' : LCGParseTree Sym (SplitNT Sym N)} {A : N}
    (hv' : ValidTree (splitPrefixGrammar G) t') (hr' : t'.root = .orig A) :
    ∃ t, ValidTree G t ∧ t.root = A ∧ t.yield = t'.yield ∧
      ∀ l r sub' B, SubtreeOcc t' l r sub' → sub'.root = .orig B →
        ∃ sub, SubtreeOcc t l r sub ∧ sub.root = B ∧ sub.yield = sub'.yield ∧
          alignRHS sub.rootRHS = sub'.rootRHS := by
  have aux : ∀ n (t' : LCGParseTree Sym (SplitNT Sym N)) (A : N),
      t'.height ≤ n → ValidTree (splitPrefixGrammar G) t' → t'.root = .orig A →
      ∃ t, ValidTree G t ∧ t.root = A ∧ t.yield = t'.yield ∧
        ∀ l r sub' B, SubtreeOcc t' l r sub' → sub'.root = .orig B →
          ∃ sub, SubtreeOcc t l r sub ∧ sub.root = B ∧ sub.yield = sub'.yield ∧
            alignRHS sub.rootRHS = sub'.rootRHS := by
    intro n
    induction n with
    | zero =>
        intro t' A hle hv' hr'
        cases t' with
        | term lhs y =>
            simp only [LCGParseTree.root] at hr'; subst hr'
            have hrule : ⟨A, .term y⟩ ∈ G.rules := by
              simp only [ValidTree, splitPrefixGrammar, splitPrefixRules, List.mem_append,
                List.mem_filterMap, List.mem_map] at hv'
              rcases hv' with ⟨r0, hr0, hopt⟩ | ⟨nt, hnt, heq⟩
              · split at hopt
                · injection hopt with h1
                  cases r0 with
                  | mk l0 rhs0 =>
                      cases rhs0 with
                      | term y0 =>
                          simp only [alignRHS, LCGRule.mk.injEq, SplitNT.orig.injEq,
                            LCGRHS.term.injEq] at h1
                          rw [← h1.1, ← h1.2]; exact hr0
                      | conj _ => simp [alignRHS] at h1
                · cases hopt
              · rcases splitSufNonterms_props hnt with ⟨_, _, _, rfl, _⟩
                cases heq
            refine ⟨.term A y, hrule, rfl, rfl, fun l r sub' B hocc hsr => ?_⟩
            cases hocc with
            | here =>
                simp only [LCGParseTree.root, SplitNT.orig.injEq] at hsr; subst hsr
                exact ⟨.term A y, .here _, rfl, rfl, rfl⟩
        | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih =>
        intro t' A hle hv' hr'
        cases t' with
        | term lhs y =>
            simp only [LCGParseTree.root] at hr'; subst hr'
            have hrule : ⟨A, .term y⟩ ∈ G.rules := by
              simp only [ValidTree, splitPrefixGrammar, splitPrefixRules, List.mem_append,
                List.mem_filterMap, List.mem_map] at hv'
              rcases hv' with ⟨r0, hr0, hopt⟩ | ⟨nt, hnt, heq⟩
              · split at hopt
                · injection hopt with h1
                  cases r0 with
                  | mk l0 rhs0 =>
                      cases rhs0 with
                      | term y0 =>
                          simp only [alignRHS, LCGRule.mk.injEq, SplitNT.orig.injEq,
                            LCGRHS.term.injEq] at h1
                          rw [← h1.1, ← h1.2]; exact hr0
                      | conj _ => simp [alignRHS] at h1
                · cases hopt
              · rcases splitSufNonterms_props hnt with ⟨_, _, _, rfl, _⟩
                cases heq
            refine ⟨.term A y, hrule, rfl, rfl, fun l r sub' B hocc hsr => ?_⟩
            cases hocc with
            | here =>
                simp only [LCGParseTree.root, SplitNT.orig.injEq] at hsr; subst hsr
                exact ⟨.term A y, .here _, rfl, rfl, rfl⟩
        | conj lhs cs' w ch' =>
            simp only [LCGParseTree.root] at hr'; subst hr'
            rcases hv' with ⟨hrule', _, hch'⟩
            have horig_rule : ∃ cs, ⟨A, .conj cs⟩ ∈ G.rules ∧ cs ≠ [] ∧
                cs' = cs.map alignConjunct ∧ isConsistentNonLeftRecRHS (.conj cs) = true := by
              simp only [splitPrefixGrammar, splitPrefixRules, List.mem_append, List.mem_filterMap,
                List.mem_map] at hrule'
              rcases hrule' with ⟨r0, hr0, hopt⟩ | ⟨nt, hnt, heq⟩
              · split at hopt
                · next hcons =>
                    injection hopt with h1
                    cases r0 with
                    | mk l0 rhs0 =>
                        cases rhs0 with
                        | term _ => simp [alignRHS] at h1
                        | conj cs =>
                            simp only [alignRHS, LCGRule.mk.injEq, SplitNT.orig.injEq,
                              LCGRHS.conj.injEq] at h1
                            rw [h1.1] at hr0
                            exact ⟨cs, hr0, (G.rules_wf _ hr0).2.1, h1.2.symm, hcons⟩
                · cases hopt
              · rcases splitSufNonterms_props hnt with ⟨_, _, _, rfl, _⟩
                cases heq
            rcases horig_rule with ⟨cs, hrule, hne, hcs_eq, hcons⟩
            subst hcs_eq
            -- Collapse each child in `ch'` (unrolling `.suf` chains when `|c.left| ≥ 2`)
            have collapseCh : ∀ cs₀ ch₀',
                ValidChildren (splitPrefixGrammar G) (cs₀.map alignConjunct) w ch₀' →
                (∀ c ∈ cs₀, c.left ≠ []) →
                (∀ c' u', ChildPair (cs₀.map alignConjunct) ch₀' c' u' → u'.height ≤ n) →
                ∃ ch₀, ValidChildren G cs₀ w ch₀ ∧
                  ∀ c' u', ChildPair (cs₀.map alignConjunct) ch₀' c' u' →
                    ∀ l r sub' B, SubtreeOcc u' l r sub' → sub'.root = .orig B →
                      ∃ c u sub l_u r_u, ChildPair cs₀ ch₀ c u ∧ SubtreeOcc u l_u r_u sub ∧
                        c'.left ++ l = c.left ++ l_u ∧ r ++ c'.right = r_u ++ c.right ∧
                        sub.root = B ∧ sub.yield = sub'.yield ∧
                        alignRHS sub.rootRHS = sub'.rootRHS := by
              intro cs₀
              induction cs₀ with
              | nil =>
                  intro ch₀' hvc _ _
                  cases ch₀' with
                  | nil => exact ⟨.nil, trivial, fun _ _ hp => by cases hp⟩
                  | cons _ _ => cases hvc
              | cons c0 cs0 ih0 =>
                  intro ch₀' hvc hnl hht
                  cases ch₀' with
                  | nil => cases hvc
                  | cons u0' us0' =>
                      rcases hvc with ⟨hu0'v, hu0'r, hu0's, hus0'⟩
                      rcases ih0 us0' hus0' (fun c hc => hnl c (List.mem_cons_of_mem c0 hc))
                        (fun c' u' hp => hht c' u' (.tail hp)) with ⟨us0, hus0v, hus0map⟩
                      have hc0ne : c0.left ≠ [] := hnl c0 (List.mem_cons_self ..)
                      cases hcl : c0.left with
                      | nil => exact absurd hcl hc0ne
                      | cons a rest =>
                          cases rest with
                          | nil =>
                              simp only [alignConjunct, hcl] at hu0'r hu0's
                              rcases ih u0' c0.nt (hht _ u0' (.head ..)) hu0'v hu0'r with
                                ⟨u0, hu0v, hu0r, hu0y, hu0map⟩
                              refine ⟨.cons u0 us0,
                                ⟨hu0v, hu0r, by rw [hcl, hu0y]; exact hu0's, hus0v⟩, ?_⟩
                              intro c' u' hp l r sub' B hocc hsr
                              cases hp with
                              | head =>
                                  rcases hu0map l r sub' B hocc hsr with
                                    ⟨sub, hsub, hsubr, hsuby, hsubrhs⟩
                                  exact ⟨c0, u0, sub, l, r, .head .., hsub,
                                    by simp [alignConjunct, hcl], by simp [alignConjunct, hcl],
                                    hsubr, hsuby, hsubrhs⟩
                              | tail hp' =>
                                  rcases hus0map c' u' hp' l r sub' B hocc hsr with
                                    ⟨c, u, sub, lu, ru, hpc, hsub, hl, hr, hsubr, hsuby, hsubrhs⟩
                                  exact ⟨c, u, sub, lu, ru, .tail hpc, hsub, hl, hr,
                                    hsubr, hsuby, hsubrhs⟩
                          | cons b tail =>
                              simp only [alignConjunct, hcl] at hu0'r hu0's
                              rcases unroll_suf_tree hu0'v hu0'r with
                                ⟨t_B, hocc_B, hr_B, hh_B, horig_B⟩
                              have hB_props := subtreeOcc_props hu0'v hocc_B
                              have hB_h : t_B.height ≤ n := by
                                have := hht _ u0' (.head ..); omega
                              rcases ih t_B c0.nt hB_h hB_props.1 hr_B with
                                ⟨u0, hu0v, hu0r, hu0y, hu0map⟩
                              have hu0_split : c0.left ++ u0.yield ++ c0.right = w := by
                                rw [hcl, hu0y]
                                have h1 : [a] ++ ((b :: tail) ++ t_B.yield ++ c0.right) ++ [] = w := by
                                  rw [hB_props.2.1]; exact hu0's
                                simpa [List.append_assoc] using h1
                              refine ⟨.cons u0 us0, ⟨hu0v, hu0r, hu0_split, hus0v⟩, ?_⟩
                              intro c' u' hp l r sub' B hocc hsr
                              cases hp with
                              | head =>
                                  rcases horig_B l r sub' hocc ⟨B, hsr⟩ with
                                    ⟨l', r', hocc', hl', hr'⟩
                                  rcases hu0map l' r' sub' B hocc' hsr with
                                    ⟨sub, hsub, hsubr, hsuby, hsubrhs⟩
                                  exact ⟨c0, u0, sub, l', r', .head .., hsub,
                                    by simp [alignConjunct, hcl, hl'],
                                    by simp [alignConjunct, hcl, hr'],
                                    hsubr, hsuby, hsubrhs⟩
                              | tail hp' =>
                                  rcases hus0map c' u' hp' l r sub' B hocc hsr with
                                    ⟨c, u, sub, lu, ru, hpc, hsub, hl, hr, hsubr, hsuby, hsubrhs⟩
                                  exact ⟨c, u, sub, lu, ru, .tail hpc, hsub, hl, hr,
                                    hsubr, hsuby, hsubrhs⟩
            have hnl_cs : ∀ c ∈ cs, c.left ≠ [] := by
              cases cs with
              | nil => exact absurd rfl hne
              | cons c0 cs' =>
                  intro c hc
                  simp only [isConsistentNonLeftRecRHS] at hcons
                  cases hcl0 : c0.left with
                  | nil => simp [hcl0] at hcons
                  | cons a0 u0 =>
                      simp only [hcl0, List.all_eq_true] at hcons
                      rcases List.mem_cons.mp hc with rfl | hmem
                      · simp [hcl0]
                      · have h1 := hcons c hmem
                        cases hcl : c.left with
                        | nil => simp [hcl] at h1
                        | cons _ _ => simp
            rcases collapseCh cs ch' hch' hnl_cs (fun c' u' hp => by
              have := childPair_height_le hp
              simp only [LCGParseTree.height] at hle; omega) with ⟨ch_G, hch_G_v, hch_G_map⟩
            refine ⟨.conj A cs w ch_G, ⟨hrule, hne, hch_G_v⟩, rfl, rfl, ?_⟩
            intro l r sub' B hocc hsr
            cases hocc with
            | here =>
                simp only [LCGParseTree.root, SplitNT.orig.injEq] at hsr; subst hsr
                exact ⟨.conj A cs w ch_G, .here _, rfl, rfl, rfl⟩
            | step hp' hsub' =>
                rename_i c' u' l' r'
                rcases hch_G_map c' u' hp' l' r' sub' B hsub' hsr with
                  ⟨c, u, sub, lu, ru, hpc, hsub, hl, hr, hsubr, hsuby, hsubrhs⟩
                rw [hl, hr]
                exact ⟨sub, SubtreeOcc.step hpc hsub, hsubr, hsuby, hsubrhs⟩
  exact aux t'.height t' A (Nat.le_refl _) hv' hr'

/-- **Lemma 3 (Olkhovsky–Okhotin 2021):** Every `LL(k)` linear conjunctive grammar `G` admits an
    equivalent aligned `LL(k)` linear conjunctive grammar over the same terminal alphabet. -/
theorem olkhovsky21_to_aligned {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) (hll : IsLLk G tbl k) :
    let G₁ := elimLeftRecGrammar G tbl k hll
    let tbl₁ := elimLeftRecTable G tbl k
    let G₂ := splitPrefixGrammar G₁
    let tbl₂ := splitPrefixTable G₁ tbl₁
    IsAligned G₂ ∧ IsLLk G₂ tbl₂ k ∧ ∀ w, InLang G₂ w ↔ InLang G w := by
  intro G₁ tbl₁ G₂ tbl₂
  rcases olkhovsky21_elim_left_rec G tbl k hll with ⟨hnlr, hll₁, hlang₁⟩
  refine ⟨splitPrefixGrammar_aligned G₁, ⟨?_, ?_⟩, ?_⟩
  · intro nt x rhs h
    cases nt with
    | orig A =>
        dsimp only [tbl₂, splitPrefixTable] at h
        cases ht : tbl₁ A x with
        | none => simp [ht] at h
        | some rhs₀ =>
            simp only [ht] at h
            split at h
            · next hcons =>
                injection h with heq; subst heq
                simp only [G₂, splitPrefixGrammar, splitPrefixRules, List.mem_append,
                  List.mem_filterMap]
                exact Or.inl ⟨⟨A, rhs₀⟩, hll₁.table_sound A x rhs₀ ht, by simp [hcons]⟩
            · cases h
    | suf u B v =>
        dsimp only [tbl₂, splitPrefixTable] at h
        split at h
        · next hmem =>
            injection h with heq; subst heq
            simp only [G₂, splitPrefixGrammar, splitPrefixRules, List.mem_append, List.mem_map]
            exact Or.inr ⟨.suf u B v, hmem, rfl⟩
        · cases h
  · intro t' l r sub' hv' hroot' hocc'
    rcases splitPrefix_backward hv' hroot' with ⟨t₁, hv₁, hr₁, _, hmap⟩
    cases hsr : sub'.root with
    | orig B =>
        rcases hmap l r sub' B hocc' hsr with ⟨sub₁, hocc₁, hsr₁, hsy₁, hrhs₁⟩
        have hp₁ : tbl₁ B (firstK k (sub'.yield ++ r)) = some sub₁.rootRHS := by
          have := hll₁.predict t₁ l r sub₁ hv₁ hr₁ hocc₁
          rwa [hsr₁, hsy₁] at this
        have hcons : isConsistentNonLeftRecRHS sub₁.rootRHS = true := by
          have hsub₁v := (subtreeOcc_props hv₁ hocc₁).1
          cases sub₁ with
          | term _ _ => rfl
          | conj _ _ _ _ => exact isConsistentNonLeftRecRHS_of_valid hnlr hsub₁v
        simp only [tbl₂, splitPrefixTable, hp₁, hcons, ↓reduceIte, hrhs₁]
    | suf u B v =>
        have hsubv' := (subtreeOcc_props hv' hocc').1
        have hmem_nt := validTree_root_mem_nonterms hsubv'
        rw [hsr] at hmem_nt
        have hmem_suf : SplitNT.suf u B v ∈ splitSufNonterms G₁ := by
          simp only [G₂, splitPrefixGrammar, splitPrefixNonterms, mem_dedupList, List.mem_append,
            List.mem_map] at hmem_nt
          rcases hmem_nt with ⟨_, _, h⟩ | hm
          · cases h
          · exact hm
        have hrule_mem : ⟨.suf u B v, sub'.rootRHS⟩ ∈ G₂.rules := by
          cases sub' with
          | term _ _ => simp only [LCGParseTree.root] at hsr; rw [hsr] at hsubv'; exact hsubv'
          | conj _ _ _ _ => simp only [LCGParseTree.root] at hsr; rw [hsr] at hsubv'; exact hsubv'.1
        have hrhs_eq : sub'.rootRHS = sufRHS u B v := by
          simp only [G₂, splitPrefixGrammar, splitPrefixRules, List.mem_append, List.mem_filterMap,
            List.mem_map] at hrule_mem
          rcases hrule_mem with ⟨_, _, hopt⟩ | ⟨nt, hnt, heq⟩
          · split at hopt
            · injection hopt with h1; cases h1
            · cases hopt
          · rcases splitSufNonterms_props hnt with ⟨u1, B1, v1, rfl, _⟩
            injection heq with h1 h2
            injection h1 with hu1 hB1 hv1
            subst hu1; subst hB1; subst hv1
            exact h2.symm
        simp only [tbl₂, splitPrefixTable, hmem_suf, ↓reduceIte, hrhs_eq]
  · intro w
    rw [← hlang₁ w]
    simp only [InLang, lcgDerives_iff_exists_tree]
    constructor
    · rintro ⟨t', hv', hr', hy'⟩
      rcases splitPrefix_backward hv' hr' with ⟨t₁, hv₁, hr₁, hy₁, _⟩
      exact ⟨t₁, hv₁, hr₁, hy₁.trans hy'⟩
    · rintro ⟨t₁, hv₁, hr₁, hy₁⟩
      rcases splitPrefix_forward hnlr hv₁ with ⟨t', hv', hr', hy'⟩
      exact ⟨t', hv', hr'.trans (congrArg SplitNT.orig hr₁), hy'.trans hy₁⟩

/-! ## Section 6: Constructions for Lemma 4 (Lookahead Suffix Push) and Lemma 5 (Left-Buffer Reduction) -/

/-- Nonterminal type for **Lemma 4**: pairs `(A, u)` where `A ∈ N` and `u ∈ Σ^{≤ k - 1}`. -/
abbrev ShiftNT (Sym N : Type) := N × List Sym

/-- Shift one aligned conjunct `([a], B, v)` by suffix `u`, moving the prefix `s = First_{k-1}(v ++ u)`
    into the nonterminal subscript `(B, s)` and leaving tail `t = (v ++ u).drop (k - 1)`. -/
def shiftConjunct {Sym N : Type} (m : Nat) (u : List Sym) (c : Conjunct Sym N) :
    Conjunct Sym (ShiftNT Sym N) :=
  let vu := c.right ++ u
  ⟨c.left, (c.nt, firstK m vu), vu.drop m⟩

/-- Shift an entire rule RHS by suffix `u` with lookahead buffer budget `m = k - 1`. -/
def shiftRHS {Sym N : Type} (m : Nat) (u : List Sym) : LCGRHS Sym N → LCGRHS Sym (ShiftNT Sym N)
  | .term y => .term (y ++ u)
  | .conj cs => .conj (cs.map (shiftConjunct m u))

/-- Finite nonterminal list for **Lemma 4** (`N × Σ^{≤ k - 1}`). -/
def shiftLookaheadNonterms {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (k : Nat) : List (ShiftNT Sym N) :=
  dedupList <|
    G.nonterms.flatMap fun A =>
      (wordsUpTo G.terminals (k - 1)).map fun u => (A, u)

/-- Finite rule list for **Lemma 4**: for every rule `A → rhs` of `G` and every `u ∈ Σ^{≤ k - 1}`,
    emit `(A, u) → shiftRHS (k - 1) u rhs`. -/
def shiftLookaheadRules {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (k : Nat) : List (LCGRule Sym (ShiftNT Sym N)) :=
  G.rules.flatMap fun r =>
    (wordsUpTo G.terminals (k - 1)).map fun u =>
      ⟨(r.lhs, u), shiftRHS (k - 1) u r.rhs⟩

/-- The short-rule-free aligned grammar `G'` constructed in **Lemma 4** (using `First_{k-1}`). -/
def shiftLookaheadGrammar {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (k : Nat) : LCGGrammar Sym (ShiftNT Sym N) where
  terminals := G.terminals
  terminals_nodup := G.terminals_nodup
  nonterms := shiftLookaheadNonterms G k
  nonterms_nodup := nodup_dedupList _
  start := (G.start, [])
  start_mem := by
    simp only [shiftLookaheadNonterms, mem_dedupList, List.mem_flatMap, List.mem_map]
    exact ⟨G.start, G.start_mem, [], (mem_wordsUpTo).mpr ⟨Nat.zero_le _, fun _ h => by cases h⟩,
      rfl⟩
  rules := shiftLookaheadRules G k
  rules_wf r hr := by
    simp only [shiftLookaheadRules, List.mem_flatMap, List.mem_map] at hr
    rcases hr with ⟨r0, hr0, u, hu, rfl⟩
    have hwf0 := G.rules_wf r0 hr0
    rcases mem_wordsUpTo.mp hu with ⟨hulen, huterm⟩
    refine ⟨?_, ?_⟩
    · simp only [shiftLookaheadNonterms, mem_dedupList, List.mem_flatMap, List.mem_map]
      exact ⟨r0.lhs, hwf0.1, u, hu, rfl⟩
    · cases hrhs : r0.rhs with
      | term y =>
          unfold RuleWF at hwf0
          rw [hrhs] at hwf0
          intro a ha
          rcases List.mem_append.mp ha with hy | hau
          · exact hwf0.2 a hy
          · exact huterm a hau
      | conj cs =>
          unfold RuleWF at hwf0
          rw [hrhs] at hwf0
          refine ⟨by simp [hwf0.2.1], fun c' hc' => ?_⟩
          rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
          have hcwf := hwf0.2.2 c hc
          have hvu : ∀ a ∈ c.right ++ u, a ∈ G.terminals := fun a ha =>
            (List.mem_append.mp ha).elim (hcwf.2.2 a) (huterm a)
          refine ⟨?_, hcwf.2.1, fun a ha => hvu a (List.mem_of_mem_drop ha)⟩
          simp only [shiftConjunct, shiftLookaheadNonterms, mem_dedupList, List.mem_flatMap,
            List.mem_map]
          exact ⟨c.nt, hcwf.1, firstK (k - 1) (c.right ++ u),
            mem_wordsUpTo.mpr ⟨firstK_length_le _ _, fun a ha => hvu a (List.mem_of_mem_take ha)⟩,
            rfl⟩

/-- Predictive `LL(k)` table for `shiftLookaheadGrammar G k`. -/
def shiftLookaheadTable {Sym N : Type} [DecidableEq Sym]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) :
    LLTable Sym (ShiftNT Sym N) :=
  fun ⟨A, u⟩ x =>
    if u ∈ wordsUpTo G.terminals (k - 1) then (tbl A x).map (shiftRHS (k - 1) u) else none

/-- Computable membership decider `derivesAligned G A w` for an aligned linear conjunctive grammar
    (terminating strictly by recursion on `w.length` since every aligned nonterminal rule consumes
    a leading terminal symbol). -/
def derivesAligned {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (A : N) (w : List Sym) : Bool :=
  G.rules.any fun r =>
    if r.lhs != A then false
    else
      match r.rhs with
      | .term y => y == w
      | .conj cs =>
          match w with
          | [] => false
          | a :: w' =>
              !cs.isEmpty &&
              cs.all fun c =>
                match c.left with
                | [b] =>
                    if b != a then false
                    else
                      match stripSuffix c.right w' with
                      | none => false
                      | some y =>
                          if _h : y.length < (a :: w').length then
                            derivesAligned G c.nt y
                          else false
                | _ => false
termination_by w.length

/-- Soundness and completeness of `derivesAligned` for every aligned grammar `G`. -/
theorem derivesAligned_eq_true_iff {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} (hal : IsAligned G) {A : N} {w : List Sym} :
    derivesAligned G A w = true ↔ LCGDerives G A w := by
  have aux : ∀ n (w : List Sym) (A : N), w.length ≤ n →
      (derivesAligned G A w = true ↔ LCGDerives G A w) := by
    intro n
    induction n with
    | zero =>
        intro w A hle
        have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hle)
        subst hw
        rw [derivesAligned]
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨r, hr, hmatch⟩
          cases hne : (r.lhs != A) with
          | true => simp [hne] at hmatch
          | false =>
              have hA : r.lhs = A := by simpa using hne
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at hmatch
              cases hrhs : r.rhs with
              | term y =>
                  simp only [hrhs, beq_iff_eq] at hmatch; subst hmatch
                  have hr' : ⟨A, .term []⟩ ∈ G.rules := by cases r; simp_all
                  exact .term hr'
              | conj cs => simp [hrhs] at hmatch
        · intro hd
          cases hd with
          | term hrule => exact ⟨⟨A, .term []⟩, hrule, by simp⟩
          | conj hrule hne hcs =>
              rename_i cs_hd
              rcases hal _ hrule with ⟨_, a, ha⟩
              cases cs_hd with
              | nil => exact absurd rfl hne
              | cons c cs' =>
                  rcases (lcgDerivesAll_iff.mp hcs) c (List.mem_cons_self ..) with ⟨y, hsplit, _⟩
                  rw [ha c (List.mem_cons_self ..)] at hsplit
                  simp at hsplit
    | succ n ih =>
        intro w A hle
        rw [derivesAligned]
        simp only [List.any_eq_true]
        constructor
        · rintro ⟨r, hr, hmatch⟩
          cases hne : (r.lhs != A) with
          | true => simp [hne] at hmatch
          | false =>
              have hA : r.lhs = A := by simpa using hne
              simp only [hne, Bool.false_eq_true, ↓reduceIte] at hmatch
              cases hrhs : r.rhs with
              | term y =>
                  simp only [hrhs, beq_iff_eq] at hmatch; subst hmatch
                  have hr' : ⟨A, .term y⟩ ∈ G.rules := by cases r; simp_all
                  exact .term hr'
              | conj cs =>
                  simp only [hrhs] at hmatch
                  cases w with
                  | nil => simp at hmatch
                  | cons a w' =>
                      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
                        List.all_eq_true] at hmatch
                      rcases hmatch with ⟨hcs_ne, hall⟩
                      have hr' : ⟨A, .conj cs⟩ ∈ G.rules := by cases r; simp_all
                      refine .conj hr' hcs_ne (lcgDerivesAll_iff.mpr fun c hc => ?_)
                      have hc_ok := hall c hc
                      cases hcl : c.left with
                      | nil => simp [hcl] at hc_ok
                      | cons b rest =>
                          cases rest with
                          | cons _ _ => simp [hcl] at hc_ok
                          | nil =>
                              simp only [hcl] at hc_ok
                              cases hba : (b != a) with
                              | true => simp [hba] at hc_ok
                              | false =>
                                  have hbeqa : b = a := by simpa using hba
                                  subst hbeqa
                                  simp only [hba, Bool.false_eq_true, ↓reduceIte] at hc_ok
                                  cases hss : stripSuffix c.right w' with
                                  | none => simp [hss] at hc_ok
                                  | some y =>
                                      simp only [hss] at hc_ok
                                      have hw'eq := stripSuffix_eq_some_iff.mp hss
                                      have hylt : y.length < (b :: w').length := by
                                        have : w'.length = y.length + c.right.length := by
                                          rw [hw'eq, List.length_append]
                                        simp only [List.length_cons]; omega
                                      simp only [hylt, ↓reduceDIte] at hc_ok
                                      have hyn : y.length ≤ n := by
                                        have hw'len : w'.length = y.length + c.right.length := by
                                          rw [hw'eq, List.length_append]
                                        simp only [List.length_cons] at hle; omega
                                      exact ⟨y, by simp [hw'eq], (ih y c.nt hyn).mp hc_ok⟩
        · intro hd
          cases hd with
          | term hrule => exact ⟨⟨A, .term w⟩, hrule, by simp⟩
          | conj hrule hne hcs =>
              rename_i cs_hd
              have hcs_all := lcgDerivesAll_iff.mp hcs
              rcases hal _ hrule with ⟨_, a, ha⟩
              cases cs_hd with
              | nil => exact absurd rfl hne
              | cons c0 cs' =>
                  rcases hcs_all c0 (List.mem_cons_self ..) with ⟨y0, hsp0, _⟩
                  rw [ha c0 (List.mem_cons_self ..)] at hsp0
                  cases w with
                  | nil => simp at hsp0
                  | cons aw w' =>
                      simp only [List.cons_append, List.cons.injEq] at hsp0
                      rcases hsp0 with ⟨rfl, _⟩
                      refine ⟨⟨A, .conj (c0 :: cs')⟩, hrule, ?_⟩
                      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                        List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_eq_true]
                      intro c hc
                      have hcl := ha c hc
                      rcases hcs_all c hc with ⟨y, hsp, hdy⟩
                      rw [hcl] at hsp
                      simp only [List.cons_append, List.nil_append, List.cons.injEq] at hsp
                      have hss : stripSuffix c.right w' = some y :=
                        stripSuffix_eq_some_iff.mpr hsp.2.symm
                      have hylt : y.length < (a :: w').length := by
                        have : w'.length = y.length + c.right.length := by
                          rw [← hsp.2, List.length_append]
                        simp only [List.length_cons]; omega
                      have hyn : y.length ≤ n := by
                        have : w'.length = y.length + c.right.length := by
                          rw [← hsp.2, List.length_append]
                        simp only [List.length_cons] at hle; omega
                      simp only [hcl, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hss,
                        hylt, ↓reduceDIte]
                      exact (ih y c.nt hyn).mpr hdy
  exact aux w.length w A (Nat.le_refl _)

/-- Nonterminal type for **Lemma 5**: pairs `(u, A)` where `u ∈ Σ^{≤ k - 1}` is the left lookahead
    buffer and `A ∈ N` (`u A` in Olkhovsky–Okhotin). -/
abbrev BufNT (Sym N : Type) := List Sym × N

/-- Finite nonterminal list for **Lemma 5** (`Σ^{≤ k - 1} × N`). -/
def bufferLL1Nonterms {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (k : Nat) : List (BufNT Sym N) :=
  dedupList <|
    (wordsUpTo G.terminals (k - 1)).flatMap fun u =>
      G.nonterms.map fun A => (u, A)

/-- Shift one aligned rule RHS of `G` by stripping the full `(k - 1)`-symbol buffer `u`
    (`k ≥ 2`, so `u = a :: u₀` when `|u| = k - 1`). -/
def stripBufferFromRHS {Sym N : Type} [DecidableEq Sym]
    (u : List Sym) (rhs : LCGRHS Sym N) : Option (LCGRHS Sym (BufNT Sym N)) :=
  match rhs with
  | .term y => (stripPrefix u y).map .term
  | .conj cs =>
      match u with
      | [] => none
      | a :: u₀ =>
          if cs.isEmpty then none
          else if cs.all (fun c => c.left == [a]) then
            some (.conj (cs.map fun c => ⟨[], (u₀, c.nt), c.right⟩))
          else none

/-- Buffer-filling rules `R_buf` for **Lemma 5** (`|u| < k - 1`, `b ∈ Σ`):
    `(u, A) → b (u ++ [b], A)`. -/
def bufferRulesBuf {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (k : Nat) : List (LCGRule Sym (BufNT Sym N)) :=
  (wordsUpTo G.terminals (k - 1)).flatMap fun u =>
    if u.length < k - 1 then
      G.nonterms.flatMap fun A =>
        G.terminals.map fun b =>
          ⟨(u, A), .conj [⟨[b], (u ++ [b], A), []⟩]⟩
    else []

/-- Simulation rules `R_G` for **Lemma 5** (`|u| = k - 1`, `b ∈ Σ ∪ {ε}`):
    strip `u` from `T(A, u ++ b)`. -/
def bufferRulesSim {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) : List (LCGRule Sym (BufNT Sym N)) :=
  let looks1 : List (List Sym) := [] :: G.terminals.map fun b => [b]
  dedupList <|
    (wordsUpTo G.terminals (k - 1)).flatMap fun u =>
      if u.length = k - 1 then
        G.nonterms.flatMap fun A =>
          looks1.filterMap fun l1 =>
            match tbl A (u ++ l1) with
            | none => none
            | some rhs =>
                (stripBufferFromRHS u rhs).map fun rhs' => ⟨(u, A), rhs'⟩
      else []

/-- Empty-buffer termination rules `R_empty` for **Lemma 5** (`|u| < k - 1` and `u ∈ L_G(A)`):
    `(u, A) → ε`. -/
def bufferRulesEmpty {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (k : Nat) : List (LCGRule Sym (BufNT Sym N)) :=
  (wordsUpTo G.terminals (k - 1)).flatMap fun u =>
    if u.length < k - 1 then
      G.nonterms.filterMap fun A =>
        if derivesAligned G A u then some ⟨(u, A), .term []⟩ else none
    else []

/-- The unaligned `LL(1)` grammar constructed in **Lemma 5** (`k ≥ 2`) before final alignment via
    Lemma 3. -/
def bufferLL1Grammar {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) (hll : IsLLk G tbl k) :
    LCGGrammar Sym (BufNT Sym N) where
  terminals := G.terminals
  terminals_nodup := G.terminals_nodup
  nonterms := bufferLL1Nonterms G k
  nonterms_nodup := nodup_dedupList _
  start := ([], G.start)
  start_mem := by
    simp only [bufferLL1Nonterms, mem_dedupList, List.mem_flatMap, List.mem_map]
    exact ⟨[], mem_wordsUpTo.mpr ⟨Nat.zero_le _, fun _ h => by cases h⟩, G.start, G.start_mem, rfl⟩
  rules := bufferRulesBuf G k ++ bufferRulesSim G tbl k ++ bufferRulesEmpty G k
  rules_wf r hr := by
    have hnt_mem : ∀ u A, u ∈ wordsUpTo G.terminals (k - 1) → A ∈ G.nonterms →
        (u, A) ∈ bufferLL1Nonterms G k := fun u A hu hA => by
      simp only [bufferLL1Nonterms, mem_dedupList, List.mem_flatMap, List.mem_map]
      exact ⟨u, hu, A, hA, rfl⟩
    simp only [List.mem_append] at hr
    rcases hr with (hbuf | hsim) | hemp
    · simp only [bufferRulesBuf, List.mem_flatMap] at hbuf
      rcases hbuf with ⟨u, hu, hrest⟩
      split at hrest
      · next hlt =>
          simp only [List.mem_flatMap, List.mem_map] at hrest
          rcases hrest with ⟨A, hA, b, hb, rfl⟩
          rcases mem_wordsUpTo.mp hu with ⟨hulen, huterm⟩
          have hub : u ++ [b] ∈ wordsUpTo G.terminals (k - 1) := by
            rw [mem_wordsUpTo]
            refine ⟨by simp; omega, fun x hx => ?_⟩
            rcases List.mem_append.mp hx with h1 | h2
            · exact huterm x h1
            · simp at h2; subst h2; exact hb
          refine ⟨hnt_mem u A hu hA, by simp, fun c hc => ?_⟩
          simp only [List.mem_singleton] at hc; subst hc
          exact ⟨hnt_mem (u ++ [b]) A hub hA,
            fun x hx => by simp at hx; subst hx; exact hb,
            fun x hx => by cases hx⟩
      · cases hrest
    · simp only [bufferRulesSim, mem_dedupList, List.mem_flatMap] at hsim
      rcases hsim with ⟨u, hu, hrest⟩
      split at hrest
      · next hlen =>
          simp only [List.mem_flatMap, List.mem_filterMap] at hrest
          rcases hrest with ⟨A, hA, l1, _, hopt⟩
          cases ht : tbl A (u ++ l1) with
          | none => simp [ht] at hopt
          | some rhs =>
              simp only [ht, Option.map_eq_some_iff] at hopt
              rcases hopt with ⟨rhs', hstrip, rfl⟩
              have hwf0 := G.rules_wf _ (hll.table_sound A (u ++ l1) rhs ht)
              refine ⟨hnt_mem u A hu hA, ?_⟩
              cases rhs with
              | term y =>
                  simp only [stripBufferFromRHS, Option.map_eq_some_iff] at hstrip
                  rcases hstrip with ⟨x, hsp, rfl⟩
                  have hy := stripPrefix_eq_some_iff.mp hsp
                  intro a ha
                  apply hwf0.2 a
                  rw [hy]; simp [ha]
              | conj cs =>
                  simp only [stripBufferFromRHS] at hstrip
                  cases u with
                  | nil => cases hstrip
                  | cons a u₀ =>
                      cases h1 : cs.isEmpty with
                      | true => simp [h1] at hstrip
                      | false =>
                          cases h2 : cs.all (fun c => c.left == [a]) with
                          | false => simp [h1, h2] at hstrip
                          | true =>
                              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte,
                                Option.some.injEq] at hstrip
                              subst hstrip
                              rcases mem_wordsUpTo.mp hu with ⟨hulen, huterm⟩
                              have hu0 : u₀ ∈ wordsUpTo G.terminals (k - 1) := by
                                rw [mem_wordsUpTo]
                                refine ⟨by simp at hulen; omega, fun x hx =>
                                  huterm x (List.mem_cons_of_mem a hx)⟩
                              refine ⟨by simp [List.isEmpty_eq_false_iff.mp h1],
                                fun c' hc' => ?_⟩
                              rcases List.mem_map.mp hc' with ⟨c, hc, rfl⟩
                              have hcwf := hwf0.2.2 c hc
                              exact ⟨hnt_mem u₀ c.nt hu0 hcwf.1,
                                (fun _ h => by cases h), hcwf.2.2⟩
      · cases hrest
    · simp only [bufferRulesEmpty, List.mem_flatMap] at hemp
      rcases hemp with ⟨u, hu, hrest⟩
      split at hrest
      · simp only [List.mem_filterMap] at hrest
        rcases hrest with ⟨A, hA, hopt⟩
        split at hopt
        · injection hopt with heq; subst heq
          exact ⟨hnt_mem u A hu hA, fun _ h => by cases h⟩
        · cases hopt
      · cases hrest

/-- Predictive `LL(1)` table for `bufferLL1Grammar G tbl k hll` (`k ≥ 2`). -/
def bufferLL1Table {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) : LLTable Sym (BufNT Sym N) :=
  fun ⟨u, A⟩ l1 =>
    if u ∈ wordsUpTo G.terminals (k - 1) ∧ A ∈ G.nonterms then
      if u.length < k - 1 then
        match l1 with
        | [] => if derivesAligned G A u then some (.term []) else none
        | [b] => if b ∈ G.terminals then some (.conj [⟨[b], (u ++ [b], A), []⟩]) else none
        | _ => none
      else if u.length = k - 1 then
        match l1 with
        | [] =>
            match tbl A u with
            | some rhs => stripBufferFromRHS u rhs
            | none => none
        | [b] =>
            if b ∈ G.terminals then
              match tbl A (u ++ [b]) with
              | some rhs => stripBufferFromRHS u rhs
              | none => none
            else none
        | _ => none
      else none
    else none

end PNP.OlkhovskyO21LinConjGrammarCore
