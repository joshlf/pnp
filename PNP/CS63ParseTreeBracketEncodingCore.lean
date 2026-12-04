/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CS63DyckAndCFGCore

/-!
# Parse-Tree Bracket Encoding and Local Regular Transition Filter

This module formalizes the forward combinatorial core of Chomsky and Schützenberger (1963)
(*The Algebraic Theory of Context-Free Languages*, pp. 118–161,
`doi:10.1016/s0049-237x(08)72023-8`): every derivation tree of a context-free grammar in
Chomsky Normal Form is uniquely encoded as a balanced Dyck word over a rule-indexed bracket
alphabet, and valid parse-tree encodings are cut out of `Dyck_k` by an explicit local
finite-state DFA (`treeFilterDFA`).

1. **CNF Parse Trees (`CNFParseTree`, `CNFParseTree.yield`, `CNFParseTree.height`):**
   Explicit derivation trees over a `CNFGrammar T N`, with exact correspondence to
   `Generates C.nonemptyCFG` (`generates_nonemptyCFG_iff_parseTree`) and `C.toCFG.lang`
   (`mem_toCFG_lang_iff_parseTree`).
2. **Parse-Tree Bracket Encoding (`bracketCount`, `slotEquivFin`, `bracketWord`, `bracketHom`):**
   Introduces one bracket pair `T(r)` per terminal rule `r : A → a` and two bracket pairs
   `L(r)`, `R(r)` per binary rule `r : A → B C`. Encodes `leaf r` as `[openT r, closeT r]` and
   `branch r tL tR` as `[openL r] ++ bracketWord tL ++ [closeL r, openR r] ++ bracketWord tR ++
   [closeR r]`. Proves `bracketWord t ∈ Dyck`, exact leaf-yield recovery
   `homWord (bracketHom C) (bracketWord t) = t.yield` under the strictly erasing homomorphism
   `bracketHom C` (`∀ b, (bracketHom C b).length ≤ 1`), and injectivity (`bracketWord_injective`).
3. **Local Regular Transition Filter (`TreeFilterState`, `treeFilterDFA`):**
   Constructs an explicit finite-state DFA `treeFilterDFA C` enforcing parent–child adjacency
   constraints: root starts with a `C.start`-rule, `openT r` is immediately followed by `closeT r`,
   `openL r` enters a left-child `B`-tree, `closeL r` is immediately followed by `openR r`,
   `openR r` enters a right-child `C`-tree, and a completed subtree closes its enclosing child
   slot or terminates at the root.
4. **Exact Bidirectional Characterization (`cs63_dyck_inter_reg_iff_parse_tree`,
   `cs63_cnf_lang_eq_hom_dyck_inter_treeFilter`):**
   Proves unconditionally that `u ∈ DyckLang (bracketCount C) ⊓ (treeFilterDFA C).accepts` iff
   either `u = [] ∧ C.acceptsEmpty = true` or `u = bracketWord t` for a valid parse tree
   `t : CNFParseTree C C.start`, yielding the exact representation
   `C.toCFG.lang = homWord (bracketHom C) '' (DyckLang (bracketCount C) ⊓ (treeFilterDFA C).accepts)`.
-/

namespace PNP.CS63ParseTreeBracketEncodingCore

open PNP.CS63DyckAndCFGCore

/-! ## Section 1: Explicit CNF Parse Trees (`CNFParseTree`) -/

/-- Explicit derivation tree rooted at nonterminal `A` in a `CNFGrammar T N`. -/
inductive CNFParseTree {T N : Type} (C : CNFGrammar T N) : N → Type where
  | leaf (r : Fin C.termRules.length) :
      CNFParseTree C (C.termRules[r.val]'r.isLt).1
  | branch (r : Fin C.binRules.length)
      (tL : CNFParseTree C (C.binRules[r.val]'r.isLt).2.1)
      (tR : CNFParseTree C (C.binRules[r.val]'r.isLt).2.2) :
      CNFParseTree C (C.binRules[r.val]'r.isLt).1

/-- The terminal leaf yield of a `CNFParseTree`. -/
def CNFParseTree.yield {T N : Type} {C : CNFGrammar T N} :
    {A : N} → CNFParseTree C A → List T
  | _, .leaf r => [(C.termRules[r.val]'r.isLt).2]
  | _, .branch _ tL tR => tL.yield ++ tR.yield

/-- The height of a `CNFParseTree` (leaves have height `0`, binary branches have
`max hL hR + 1`). -/
def CNFParseTree.height {T N : Type} {C : CNFGrammar T N} :
    {A : N} → CNFParseTree C A → ℕ
  | _, .leaf _ => 0
  | _, .branch _ tL tR => max tL.height tR.height + 1

/-- Every `CNFParseTree` has nonempty leaf yield. -/
theorem CNFParseTree.yield_ne_nil {T N : Type} {C : CNFGrammar T N} {A : N}
    (t : CNFParseTree C A) : t.yield ≠ [] := by
  induction t with
  | leaf _ => simp [CNFParseTree.yield]
  | branch _ _ _ ihL _ =>
    intro h
    exact ihL (List.append_eq_nil_iff.mp h).1

/-- Every `CNFParseTree C A` witnesses a valid derivation in `C.nonemptyCFG`. -/
theorem CNFParseTree.generates_yield {T N : Type} {C : CNFGrammar T N} {A : N}
    (t : CNFParseTree C A) : Generates C.nonemptyCFG A t.yield := by
  induction t with
  | leaf r =>
    refine Generates.rule ?_ (Gen.cons_term Gen.nil)
    simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map]
    exact Or.inr ⟨C.termRules[r.val]'r.isLt, List.getElem_mem r.isLt, rfl⟩
  | branch r _ _ ihL ihR =>
    refine Generates.rule ?_ (gen_pair_nonterm_iff.mpr ⟨_, _, rfl, ihL, ihR⟩)
    simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map]
    exact Or.inl ⟨C.binRules[r.val]'r.isLt, List.getElem_mem r.isLt, rfl⟩

/-- Exact equivalence between `Generates C.nonemptyCFG A w` and existence of a `CNFParseTree C A`
with yield `w`. -/
theorem generates_nonemptyCFG_iff_parseTree {T N : Type} (C : CNFGrammar T N) (A : N)
    (w : List T) :
    Generates C.nonemptyCFG A w ↔ ∃ t : CNFParseTree C A, t.yield = w := by
  constructor
  · intro h
    have haux : ∀ {α : List (CS63DyckAndCFGCore.Symbol T N)} {w : List T},
        Gen C.nonemptyCFG α w →
        (∀ X, α = [Sum.inr X] → ∃ t : CNFParseTree C X, t.yield = w) ∧
        (∀ B D, α = [Sum.inr B, Sum.inr D] →
          ∃ w₁ w₂, w = w₁ ++ w₂ ∧
            (∃ tL : CNFParseTree C B, tL.yield = w₁) ∧
            (∃ tR : CNFParseTree C D, tR.yield = w₂)) := by
      intro α w hg
      induction hg with
      | nil => exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
      | cons_term _ _ => exact ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩
      | @cons_nonterm X rhs α w₁ w₂ hr h₁ h₂ ih₁ ih₂ =>
        have hX : ∃ t : CNFParseTree C X, t.yield = w₁ := by
          simp only [CNFGrammar.nonemptyCFG, List.mem_append, List.mem_map] at hr
          rcases hr with ⟨⟨X', B, D⟩, hbin, hEq⟩ | ⟨⟨X', a⟩, hterm, hEq⟩
          · cases hEq
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hbin
            let r : Fin C.binRules.length := ⟨idx, hidx⟩
            obtain ⟨u₁, u₂, rfl, ⟨tL, htL⟩, ⟨tR, htR⟩⟩ := ih₁.2 B D rfl
            have h1 : (C.binRules[r.val]'r.isLt).1 = X' := congrArg Prod.fst hget
            have h2 : (C.binRules[r.val]'r.isLt).2.1 = B := congrArg (fun p => p.2.1) hget
            have h3 : (C.binRules[r.val]'r.isLt).2.2 = D := congrArg (fun p => p.2.2) hget
            refine ⟨h1 ▸ CNFParseTree.branch r (h2.symm ▸ tL) (h3.symm ▸ tR), ?_⟩
            cases h1; cases h2; cases h3
            simp [CNFParseTree.yield, htL, htR]
          · cases hEq
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hterm
            let r : Fin C.termRules.length := ⟨idx, hidx⟩
            have hw1 := gen_singleton_term_iff.mp h₁
            subst hw1
            have h1 : (C.termRules[r.val]'r.isLt).1 = X' := congrArg Prod.fst hget
            have h2 : (C.termRules[r.val]'r.isLt).2 = a := congrArg Prod.snd hget
            refine ⟨h1 ▸ CNFParseTree.leaf r, ?_⟩
            cases h1; simp [CNFParseTree.yield, h2]
        refine ⟨fun Y hEq => ?_, fun B D hEq => ?_⟩
        · obtain ⟨hY, rfl⟩ := List.cons.inj hEq
          cases hY
          rw [gen_nil_iff.mp h₂, List.append_nil]
          exact hX
        · obtain ⟨hB, hrest⟩ := List.cons.inj hEq
          cases hB
          exact ⟨w₁, w₂, rfl, hX, ih₂.1 D hrest⟩
    exact (haux h).1 A rfl
  · rintro ⟨t, rfl⟩
    exact t.generates_yield

/-- Full-language parse-tree characterization for a start-separated `CNFGrammar`. -/
theorem mem_toCFG_lang_iff_parseTree {T N : Type} (C : CNFGrammar T N) (hsep : C.StartSeparated)
    (w : List T) :
    w ∈ C.toCFG.lang ↔
      (w = [] ∧ C.acceptsEmpty = true) ∨ ∃ t : CNFParseTree C C.start, t.yield = w := by
  rw [mem_lang_iff_generates, C.generates_toCFG_iff_nonempty hsep]
  change Generates C.nonemptyCFG C.start w ∨
      (C.start = C.start ∧ w = [] ∧ C.acceptsEmpty = true) ↔ _
  rw [generates_nonemptyCFG_iff_parseTree]
  tauto

/-! ## Section 2: Parse-Tree Bracket Alphabet, Encoding, and Erasing Homomorphism -/

/-- Number of matched bracket pairs needed to encode parse trees of `C`: one pair per terminal
rule plus two pairs (left-child and right-child) per binary rule. -/
def bracketCount {T N : Type} (C : CNFGrammar T N) : ℕ :=
  C.termRules.length + 2 * C.binRules.length

/-- Structured bracket slot: `Sum.inl r` for terminal rule `r`, `Sum.inr (r, false)` for the
left child of binary rule `r`, and `Sum.inr (r, true)` for the right child of binary rule `r`. -/
abbrev BracketSlot {T N : Type} (C : CNFGrammar T N) :=
  Sum (Fin C.termRules.length) (Fin C.binRules.length × Bool)

/-- Explicit bijection between `BracketSlot C` and `Fin (bracketCount C)`. -/
def slotEquivFin {T N : Type} (C : CNFGrammar T N) :
    BracketSlot C ≃ Fin (bracketCount C) where
  toFun := fun
    | Sum.inl r => ⟨r.val, by unfold bracketCount; omega⟩
    | Sum.inr (r, false) => ⟨C.termRules.length + 2 * r.val, by unfold bracketCount; omega⟩
    | Sum.inr (r, true) => ⟨C.termRules.length + 2 * r.val + 1, by unfold bracketCount; omega⟩
  invFun := fun idx =>
    if h : idx.val < C.termRules.length then
      Sum.inl ⟨idx.val, h⟩
    else
      let d := idx.val - C.termRules.length
      Sum.inr (⟨d / 2, by
        have hlt : idx.val < C.termRules.length + 2 * C.binRules.length := idx.isLt
        omega⟩, decide (d % 2 = 1))
  left_inv := fun s => by
    rcases s with r | ⟨r, b⟩
    · simp only [r.isLt, ↓reduceDIte]
    · cases b
      · have hnot : ¬ C.termRules.length + 2 * r.val < C.termRules.length := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
        have hd : 2 * r.val / 2 = r.val := by omega
        have hm : 2 * r.val % 2 = 0 := by omega
        simp [hd, hm]
      · have hnot : ¬ C.termRules.length + 2 * r.val + 1 < C.termRules.length := by omega
        simp only [hnot, ↓reduceDIte]
        have hsub : C.termRules.length + 2 * r.val + 1 - C.termRules.length = 2 * r.val + 1 := by
          omega
        simp only [hsub]
        have hd : (2 * r.val + 1) / 2 = r.val := by omega
        have hm : (2 * r.val + 1) % 2 = 1 := by omega
        simp [hd, hm]
  right_inv := fun idx => by
    dsimp only
    split_ifs with h
    · rfl
    · by_cases hm : (idx.val - C.termRules.length) % 2 = 1
      · simp only [hm, decide_true]
        apply Fin.ext; dsimp only; omega
      · simp only [hm, decide_false]
        apply Fin.ext; dsimp only; omega

/-- Opening bracket for terminal rule `r`. -/
def openTerm {T N : Type} (C : CNFGrammar T N) (r : Fin C.termRules.length) :
    Bracket (bracketCount C) :=
  openB (slotEquivFin C (Sum.inl r))

/-- Closing bracket for terminal rule `r`. -/
def closeTerm {T N : Type} (C : CNFGrammar T N) (r : Fin C.termRules.length) :
    Bracket (bracketCount C) :=
  closeB (slotEquivFin C (Sum.inl r))

/-- Opening bracket for the left child of binary rule `r`. -/
def openLeft {T N : Type} (C : CNFGrammar T N) (r : Fin C.binRules.length) :
    Bracket (bracketCount C) :=
  openB (slotEquivFin C (Sum.inr (r, false)))

/-- Closing bracket for the left child of binary rule `r`. -/
def closeLeft {T N : Type} (C : CNFGrammar T N) (r : Fin C.binRules.length) :
    Bracket (bracketCount C) :=
  closeB (slotEquivFin C (Sum.inr (r, false)))

/-- Opening bracket for the right child of binary rule `r`. -/
def openRight {T N : Type} (C : CNFGrammar T N) (r : Fin C.binRules.length) :
    Bracket (bracketCount C) :=
  openB (slotEquivFin C (Sum.inr (r, true)))

/-- Closing bracket for the right child of binary rule `r`. -/
def closeRight {T N : Type} (C : CNFGrammar T N) (r : Fin C.binRules.length) :
    Bracket (bracketCount C) :=
  closeB (slotEquivFin C (Sum.inr (r, true)))

/-- Encodes a `CNFParseTree C A` as a balanced Dyck word over `Bracket (bracketCount C)`. -/
def bracketWord {T N : Type} {C : CNFGrammar T N} :
    {A : N} → CNFParseTree C A → List (Bracket (bracketCount C))
  | _, .leaf r => [openTerm C r, closeTerm C r]
  | _, .branch r tL tR =>
      [openLeft C r] ++ bracketWord tL ++ [closeLeft C r, openRight C r] ++
      bracketWord tR ++ [closeRight C r]

/-- Strictly erasing homomorphism mapping each terminal-leaf open bracket `openTerm C r` to its
terminal letter `[(C.termRules[r]).2]` and erasing every other bracket to `[]`. -/
def bracketHom {T N : Type} (C : CNFGrammar T N) : Bracket (bracketCount C) → List T
  | Sum.inl idx =>
      match (slotEquivFin C).symm idx with
      | Sum.inl r => [(C.termRules[r.val]'r.isLt).2]
      | Sum.inr _ => []
  | Sum.inr _ => []

/-- Predicate characterizing strictly erasing (alphabetical) homomorphisms `|h(b)| ≤ 1`. -/
def IsErasingHom {Γ T : Type} (h : Γ → List T) : Prop :=
  ∀ b, (h b).length ≤ 1

/-- `bracketHom C` is strictly erasing (`|bracketHom C b| ≤ 1` for every bracket `b`). -/
theorem bracketHom_isErasing {T N : Type} (C : CNFGrammar T N) :
    IsErasingHom (bracketHom C) := by
  intro b
  cases b with
  | inl idx =>
    unfold bracketHom
    cases h : (slotEquivFin C).symm idx <;> simp [h]
  | inr _ => simp [bracketHom]

/-- `bracketHom C` maps `openTerm C r` to its singleton terminal word. -/
@[simp] theorem bracketHom_openTerm {T N : Type} (C : CNFGrammar T N) (r : Fin C.termRules.length) :
    bracketHom C (openTerm C r) = [(C.termRules[r.val]'r.isLt).2] := by
  simp [openTerm, openB, bracketHom]

/-- `bracketHom C` erases `closeTerm C r`. -/
@[simp] theorem bracketHom_closeTerm {T N : Type} (C : CNFGrammar T N)
    (r : Fin C.termRules.length) :
    bracketHom C (closeTerm C r) = [] := rfl

/-- `bracketHom C` erases `openLeft C r`. -/
@[simp] theorem bracketHom_openLeft {T N : Type} (C : CNFGrammar T N) (r : Fin C.binRules.length) :
    bracketHom C (openLeft C r) = [] := by
  simp [openLeft, openB, bracketHom]

/-- `bracketHom C` erases `closeLeft C r`. -/
@[simp] theorem bracketHom_closeLeft {T N : Type} (C : CNFGrammar T N)
    (r : Fin C.binRules.length) :
    bracketHom C (closeLeft C r) = [] := rfl

/-- `bracketHom C` erases `openRight C r`. -/
@[simp] theorem bracketHom_openRight {T N : Type} (C : CNFGrammar T N)
    (r : Fin C.binRules.length) :
    bracketHom C (openRight C r) = [] := by
  simp [openRight, openB, bracketHom]

/-- `bracketHom C` erases `closeRight C r`. -/
@[simp] theorem bracketHom_closeRight {T N : Type} (C : CNFGrammar T N)
    (r : Fin C.binRules.length) :
    bracketHom C (closeRight C r) = [] := rfl

/-- Every parse-tree encoding `bracketWord t` is nonempty. -/
theorem bracketWord_ne_nil {T N : Type} {C : CNFGrammar T N} {A : N}
    (t : CNFParseTree C A) : bracketWord t ≠ [] := by
  cases t <;> simp [bracketWord]

/-- Every parse-tree encoding `bracketWord t` is a valid balanced Dyck word. -/
theorem bracketWord_mem_dyck {T N : Type} {C : CNFGrammar T N} {A : N}
    (t : CNFParseTree C A) : Dyck (bracketCount C) (bracketWord t) := by
  induction t with
  | leaf r =>
    simpa [bracketWord, openTerm, closeTerm] using
      Dyck.wrap (slotEquivFin C (Sum.inl r)) Dyck.nil
  | branch r tL tR ihL ihR =>
    have hL : Dyck (bracketCount C)
        (openLeft C r :: bracketWord tL ++ [closeLeft C r]) :=
      Dyck.wrap (slotEquivFin C (Sum.inr (r, false))) ihL
    have hR : Dyck (bracketCount C)
        (openRight C r :: bracketWord tR ++ [closeRight C r]) :=
      Dyck.wrap (slotEquivFin C (Sum.inr (r, true))) ihR
    have hEq : bracketWord (CNFParseTree.branch r tL tR) =
        (openLeft C r :: bracketWord tL ++ [closeLeft C r]) ++
        (openRight C r :: bracketWord tR ++ [closeRight C r]) := by
      simp [bracketWord, List.append_assoc]
    rw [hEq]
    exact Dyck.append hL hR

/-- Projecting `bracketWord t` through `bracketHom C` recovers the exact leaf yield `t.yield`. -/
theorem homWord_bracketWord_eq_yield {T N : Type} {C : CNFGrammar T N} {A : N}
    (t : CNFParseTree C A) :
    homWord (bracketHom C) (bracketWord t) = t.yield := by
  induction t with
  | leaf r => simp [bracketWord, CNFParseTree.yield]
  | branch r tL tR ihL ihR =>
    simp [bracketWord, CNFParseTree.yield, ihL, ihR]

/-- Heterogeneous injectivity of `bracketWord`: equal bracket words come from equal roots and
heterogeneously equal parse trees. -/
theorem bracketWord_injective_heq {T N : Type} {C : CNFGrammar T N} :
    ∀ {A₁ A₂ : N} (t₁ : CNFParseTree C A₁) (t₂ : CNFParseTree C A₂),
      bracketWord t₁ = bracketWord t₂ → A₁ = A₂ ∧ HEq t₁ t₂ := by
  intro A₁ A₂ t₁
  induction t₁ generalizing A₂ with
  | leaf r₁ =>
    intro t₂ hEq
    cases t₂ with
    | leaf r₂ =>
      have hhead : openTerm C r₁ = openTerm C r₂ := (List.cons.inj hEq).1
      have hidx : slotEquivFin C (Sum.inl r₁) = slotEquivFin C (Sum.inl r₂) :=
        Sum.inl.inj hhead
      have hslot : (Sum.inl r₁ : BracketSlot C) = Sum.inl r₂ := (slotEquivFin C).injective hidx
      cases Sum.inl.inj hslot
      exact ⟨rfl, HEq.rfl⟩
    | branch r₂ tL tR =>
      have hhead : openTerm C r₁ = openLeft C r₂ := by
        simpa [bracketWord] using congrArg List.head? hEq
      have hidx := Sum.inl.inj hhead
      have hslot := (slotEquivFin C).injective hidx
      cases hslot
  | branch r₁ tL₁ tR₁ ihL ihR =>
    intro t₂ hEq
    cases t₂ with
    | leaf r₂ =>
      have hhead : openLeft C r₁ = openTerm C r₂ := by
        simpa [bracketWord] using congrArg List.head? hEq
      have hidx := Sum.inl.inj hhead
      have hslot := (slotEquivFin C).injective hidx
      cases hslot
    | branch r₂ tL₂ tR₂ =>
      have hhead : openLeft C r₁ = openLeft C r₂ := by
        simpa [bracketWord] using congrArg List.head? hEq
      have hidx := Sum.inl.inj hhead
      have hslot := (slotEquivFin C).injective hidx
      have hr : r₁ = r₂ := congrArg Prod.fst (Sum.inr.inj hslot)
      subst hr
      simp only [bracketWord, List.cons_append, List.cons.injEq,
        true_and] at hEq
      have hEq' : bracketWord tL₁ ++ closeLeft C r₁ ::
            (openRight C r₁ :: bracketWord tR₁ ++ [closeRight C r₁]) =
          bracketWord tL₂ ++ closeLeft C r₁ ::
            (openRight C r₁ :: bracketWord tR₂ ++ [closeRight C r₁]) := by
        simpa [List.append_assoc] using hEq
      obtain ⟨hL, htail⟩ := dyck_prime_decomp_unique (bracketWord_mem_dyck tL₁)
        (bracketWord_mem_dyck tL₂) hEq'
      have hR' : bracketWord tR₁ ++ [closeRight C r₁] = bracketWord tR₂ ++ [closeRight C r₁] :=
        (List.cons.inj htail).2
      have hR : bracketWord tR₁ = bracketWord tR₂ :=
        List.append_cancel_right hR'
      have htL : tL₁ = tL₂ := eq_of_heq (ihL tL₂ hL).2
      have htR : tR₁ = tR₂ := eq_of_heq (ihR tR₂ hR).2
      rw [htL, htR]
      exact ⟨rfl, HEq.rfl⟩

/-- `bracketWord` is injective: distinct parse trees produce distinct Dyck words. -/
theorem bracketWord_injective {T N : Type} {C : CNFGrammar T N} {A : N}
    (t₁ t₂ : CNFParseTree C A) (hEq : bracketWord t₁ = bracketWord t₂) : t₁ = t₂ :=
  eq_of_heq (bracketWord_injective_heq t₁ t₂ hEq).2

/-! ## Section 3: Local Regular Transition Filter (`treeFilterDFA`) -/

/-- Finite state space of the local regular parse-tree filter DFA for `C`. -/
inductive TreeFilterState {T N : Type} (C : CNFGrammar T N) where
  | init
  | expectStart (A : N)
  | expectCloseTerm (r : Fin C.termRules.length)
  | expectOpenRight (r : Fin C.binRules.length)
  | afterTree (A : N)
  | dead
  deriving DecidableEq

instance treeFilterStateFintype {T N : Type} [Fintype N] (C : CNFGrammar T N) :
    Fintype (TreeFilterState C) := by
  let e : TreeFilterState C ≃
      Unit ⊕ N ⊕ Fin C.termRules.length ⊕ Fin C.binRules.length ⊕ N ⊕ Unit :=
    { toFun := fun
        | .init => Sum.inl ()
        | .expectStart A => Sum.inr (Sum.inl A)
        | .expectCloseTerm r => Sum.inr (Sum.inr (Sum.inl r))
        | .expectOpenRight r => Sum.inr (Sum.inr (Sum.inr (Sum.inl r)))
        | .afterTree A => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl A))))
        | .dead => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
      invFun := fun
        | Sum.inl () => .init
        | Sum.inr (Sum.inl A) => .expectStart A
        | Sum.inr (Sum.inr (Sum.inl r)) => .expectCloseTerm r
        | Sum.inr (Sum.inr (Sum.inr (Sum.inl r))) => .expectOpenRight r
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl A)))) => .afterTree A
        | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) => .dead
      left_inv := fun s => by cases s <;> rfl
      right_inv := fun s => by rcases s with ⟨⟩ | _ | _ | _ | _ | ⟨⟩ <;> rfl }
  exact Fintype.ofEquiv _ e.symm

/-- Helper transition from `.expectStart A` (shared by `.init` at `C.start`). -/
def treeFilterStartStep {T N : Type} [DecidableEq N] (C : CNFGrammar T N) (A : N) :
    Bracket (bracketCount C) → TreeFilterState C
  | Sum.inl idx =>
      match (slotEquivFin C).symm idx with
      | Sum.inl r =>
          if (C.termRules[r.val]'r.isLt).1 = A then .expectCloseTerm r else .dead
      | Sum.inr (r, false) =>
          if (C.binRules[r.val]'r.isLt).1 = A then
            .expectStart (C.binRules[r.val]'r.isLt).2.1
          else .dead
      | Sum.inr (_, true) => .dead
  | Sum.inr _ => .dead

/-- Transition function of `treeFilterDFA C` checking local parent–child adjacency constraints. -/
def treeFilterStep {T N : Type} [DecidableEq N] (C : CNFGrammar T N) :
    TreeFilterState C → Bracket (bracketCount C) → TreeFilterState C
  | .init, b => treeFilterStartStep C C.start b
  | .expectStart A, b => treeFilterStartStep C A b
  | .expectCloseTerm r, Sum.inr idx =>
      match (slotEquivFin C).symm idx with
      | Sum.inl r' =>
          if r' = r then .afterTree (C.termRules[r.val]'r.isLt).1 else .dead
      | Sum.inr _ => .dead
  | .expectCloseTerm _, Sum.inl _ => .dead
  | .expectOpenRight r, Sum.inl idx =>
      match (slotEquivFin C).symm idx with
      | Sum.inr (r', true) =>
          if r' = r then .expectStart (C.binRules[r.val]'r.isLt).2.2 else .dead
      | _ => .dead
  | .expectOpenRight _, Sum.inr _ => .dead
  | .afterTree A, Sum.inr idx =>
      match (slotEquivFin C).symm idx with
      | Sum.inr (p, false) =>
          if (C.binRules[p.val]'p.isLt).2.1 = A then .expectOpenRight p else .dead
      | Sum.inr (p, true) =>
          if (C.binRules[p.val]'p.isLt).2.2 = A then
            .afterTree (C.binRules[p.val]'p.isLt).1
          else .dead
      | Sum.inl _ => .dead
  | .afterTree _, Sum.inl _ => .dead
  | .dead, _ => .dead

/-- Explicit local regular transition filter DFA for a `CNFGrammar T N`. -/
def treeFilterDFA {T N : Type} [DecidableEq N] (C : CNFGrammar T N) :
    DFA (Bracket (bracketCount C)) (TreeFilterState C) where
  step := treeFilterStep C
  start := .init
  accept := { s | s = .afterTree C.start ∨ (C.acceptsEmpty = true ∧ s = .init) }

/-- Executable acceptance predicate for `treeFilterDFA C` (kernel-decidable without `Classical`). -/
def treeFilterAcceptBool {T N : Type} [DecidableEq N] (C : CNFGrammar T N) :
    TreeFilterState C → Bool
  | .afterTree A => decide (A = C.start)
  | .init => C.acceptsEmpty
  | _ => false

/-- `treeFilterAcceptBool C s = true` iff `s ∈ (treeFilterDFA C).accept`. -/
theorem treeFilterAcceptBool_iff {T N : Type} [DecidableEq N] (C : CNFGrammar T N)
    (s : TreeFilterState C) :
    treeFilterAcceptBool C s = true ↔ s ∈ (treeFilterDFA C).accept := by
  cases s with
  | init => simp [treeFilterAcceptBool, treeFilterDFA]
  | expectStart _ => simp [treeFilterAcceptBool, treeFilterDFA]
  | expectCloseTerm _ => simp [treeFilterAcceptBool, treeFilterDFA]
  | expectOpenRight _ => simp [treeFilterAcceptBool, treeFilterDFA]
  | afterTree A => simp [treeFilterAcceptBool, treeFilterDFA]
  | dead => simp [treeFilterAcceptBool, treeFilterDFA]

/-- The dead state is an absorbing sink of `treeFilterDFA C`. -/
@[simp] theorem treeFilterDFA_evalFrom_dead {T N : Type} [DecidableEq N] (C : CNFGrammar T N)
    (u : List (Bracket (bracketCount C))) :
    (treeFilterDFA C).evalFrom .dead u = .dead := by
  induction u with
  | nil => rfl
  | cons _ _ ih => exact ih

/-- On any nonempty input, starting from `.init` coincides with starting from
`.expectStart C.start`. -/
theorem treeFilterDFA_evalFrom_init_cons {T N : Type} [DecidableEq N] (C : CNFGrammar T N)
    (b : Bracket (bracketCount C)) (u : List (Bracket (bracketCount C))) :
    (treeFilterDFA C).evalFrom .init (b :: u) =
      (treeFilterDFA C).evalFrom (.expectStart C.start) (b :: u) := rfl

/-- No single transition of `treeFilterStartStep` ever enters `.init`. -/
private theorem treeFilterStartStep_ne_init {T N : Type} [DecidableEq N] (C : CNFGrammar T N)
    (A : N) (b : Bracket (bracketCount C)) :
    treeFilterStartStep C A b ≠ .init := by
  cases b with
  | inl idx =>
    unfold treeFilterStartStep
    cases h : (slotEquivFin C).symm idx with
    | inl r => simp only [h]; split_ifs <;> simp
    | inr p => rcases p with ⟨r, _ | _⟩ <;> simp only [h] <;> (try split_ifs) <;> simp
  | inr _ => simp [treeFilterStartStep]

/-- No single transition of `treeFilterDFA C` ever enters `.init`. -/
theorem treeFilterStep_ne_init {T N : Type} [DecidableEq N] (C : CNFGrammar T N)
    (s : TreeFilterState C) (b : Bracket (bracketCount C)) :
    treeFilterStep C s b ≠ .init := by
  cases s with
  | init => exact treeFilterStartStep_ne_init C C.start b
  | expectStart A => exact treeFilterStartStep_ne_init C A b
  | expectCloseTerm r =>
    cases b with
    | inl _ => simp [treeFilterStep]
    | inr idx =>
      unfold treeFilterStep
      cases h : (slotEquivFin C).symm idx with
      | inl r' => simp only [h]; split_ifs <;> simp
      | inr _ => simp [h]
  | expectOpenRight r =>
    cases b with
    | inl idx =>
      unfold treeFilterStep
      cases h : (slotEquivFin C).symm idx with
      | inl _ => simp [h]
      | inr p => rcases p with ⟨r', _ | _⟩ <;> simp only [h] <;> (try split_ifs) <;> simp
    | inr _ => simp [treeFilterStep]
  | afterTree A =>
    cases b with
    | inl _ => simp [treeFilterStep]
    | inr idx =>
      unfold treeFilterStep
      cases h : (slotEquivFin C).symm idx with
      | inl _ => simp [h]
      | inr p => rcases p with ⟨p', _ | _⟩ <;> simp only [h] <;> split_ifs <;> simp
  | dead => simp [treeFilterStep]

/-- Evaluating a nonempty word never lands in `.init`. -/
theorem treeFilterDFA_evalFrom_ne_init {T N : Type} [DecidableEq N] (C : CNFGrammar T N)
    (s : TreeFilterState C) (u : List (Bracket (bracketCount C))) (hne : u ≠ []) :
    (treeFilterDFA C).evalFrom s u ≠ .init := by
  induction u generalizing s with
  | nil => exact (hne rfl).elim
  | cons b u ih =>
    cases u with
    | nil => exact treeFilterStep_ne_init C s b
    | cons b' u' => exact ih (treeFilterStep C s b) (by simp)

/-! ## Section 4: Exact Bidirectional Characterization (`Dyck_k ∩ L(treeFilterDFA C)`) -/

/-- **Completeness of `treeFilterDFA C`:** Running `treeFilterDFA C` from `.expectStart A` on the
encoding `bracketWord t` of any `t : CNFParseTree C A` arrives cleanly at `.afterTree A`. -/
theorem treeFilterDFA_evalFrom_bracketWord {T N : Type} [DecidableEq N] {C : CNFGrammar T N} :
    ∀ {A : N} (t : CNFParseTree C A),
      (treeFilterDFA C).evalFrom (.expectStart A) (bracketWord t) = .afterTree A := by
  intro A t
  induction t with
  | leaf r =>
    simp [bracketWord, DFA.evalFrom_cons, treeFilterDFA, treeFilterStep, treeFilterStartStep,
      openTerm, closeTerm, openB, closeB]
  | branch r tL tR ihL ihR =>
    have hEq : bracketWord (CNFParseTree.branch r tL tR) =
        openLeft C r :: (bracketWord tL ++
          (closeLeft C r :: (openRight C r :: (bracketWord tR ++ [closeRight C r])))) := by
      simp [bracketWord, List.append_assoc]
    rw [hEq, DFA.evalFrom_cons]
    have h1 : (treeFilterDFA C).step (.expectStart (C.binRules[r.val]'r.isLt).1) (openLeft C r) =
        .expectStart (C.binRules[r.val]'r.isLt).2.1 := by
      simp [treeFilterDFA, treeFilterStep, treeFilterStartStep, openLeft, openB]
    rw [h1, DFA.evalFrom_of_append, ihL, DFA.evalFrom_cons]
    have h2 : (treeFilterDFA C).step (.afterTree (C.binRules[r.val]'r.isLt).2.1) (closeLeft C r) =
        .expectOpenRight r := by
      simp [treeFilterDFA, treeFilterStep, closeLeft, closeB]
    rw [h2, DFA.evalFrom_cons]
    have h3 : (treeFilterDFA C).step (.expectOpenRight r) (openRight C r) =
        .expectStart (C.binRules[r.val]'r.isLt).2.2 := by
      simp [treeFilterDFA, treeFilterStep, openRight, openB]
    rw [h3, DFA.evalFrom_of_append, ihR, DFA.evalFrom_cons]
    have h4 : (treeFilterDFA C).step (.afterTree (C.binRules[r.val]'r.isLt).2.2) (closeRight C r) =
        .afterTree (C.binRules[r.val]'r.isLt).1 := by
      simp [treeFilterDFA, treeFilterStep, closeRight, closeB]
    rw [h4]
    rfl

/-- Every parse-tree encoding `bracketWord t` (rooted at `C.start`) is accepted by
`treeFilterDFA C`. -/
theorem bracketWord_mem_treeFilterDFA {T N : Type} [DecidableEq N] {C : CNFGrammar T N}
    (t : CNFParseTree C C.start) :
    bracketWord t ∈ (treeFilterDFA C).accepts := by
  have hne := bracketWord_ne_nil t
  cases hw : bracketWord t with
  | nil => exact (hne hw).elim
  | cons b u =>
    rw [DFA.mem_accepts]
    change (treeFilterDFA C).evalFrom .init (b :: u) ∈ (treeFilterDFA C).accept
    rw [treeFilterDFA_evalFrom_init_cons, ← hw, treeFilterDFA_evalFrom_bracketWord t]
    exact Or.inl rfl

/-- Helper: if `u` is balanced and starts from `.afterTree A` without entering `.dead`, then `u`
must be empty (since every nonempty Dyck word begins with an opening bracket, and `.afterTree A`
rejects all opening brackets). -/
private theorem dyck_afterTree_eq_nil {T N : Type} [DecidableEq N] (C : CNFGrammar T N)
    {A : N} {u : List (Bracket (bracketCount C))}
    (hdyck : Dyck (bracketCount C) u)
    (hndead : (treeFilterDFA C).evalFrom (.afterTree A) u ≠ .dead) :
    u = [] := by
  by_contra hne
  obtain ⟨i, u₁, u₂, rfl, _, _⟩ := dyck_prime_decomp hdyck hne
  apply hndead
  rw [List.cons_append, DFA.evalFrom_cons]
  have hstep : (treeFilterDFA C).step (.afterTree A) (openB i) = .dead := rfl
  rw [hstep, treeFilterDFA_evalFrom_dead]

/-- Helper: if `u` is balanced and starts from `.expectCloseTerm r` without entering `.dead`,
then `u` must be empty. -/
private theorem dyck_expectCloseTerm_eq_nil {T N : Type} [DecidableEq N] (C : CNFGrammar T N)
    {r : Fin C.termRules.length} {u : List (Bracket (bracketCount C))}
    (hdyck : Dyck (bracketCount C) u)
    (hndead : (treeFilterDFA C).evalFrom (.expectCloseTerm r) u ≠ .dead) :
    u = [] := by
  by_contra hne
  obtain ⟨i, u₁, u₂, rfl, _, _⟩ := dyck_prime_decomp hdyck hne
  apply hndead
  rw [List.cons_append, DFA.evalFrom_cons]
  have hstep : (treeFilterDFA C).step (.expectCloseTerm r) (openB i) = .dead := rfl
  rw [hstep, treeFilterDFA_evalFrom_dead]

/-- Helper: only `.afterTree (C.binRules[r]).2.1` has a non-dead transition on `closeLeft C r`. -/
private theorem step_closeLeft_ne_dead {T N : Type} [DecidableEq N] (C : CNFGrammar T N)
    (r : Fin C.binRules.length) (s : TreeFilterState C)
    (hndead : (treeFilterDFA C).step s (closeLeft C r) ≠ .dead) :
    s = .afterTree (C.binRules[r.val]'r.isLt).2.1 ∧
    (treeFilterDFA C).step s (closeLeft C r) = .expectOpenRight r := by
  cases s with
  | init =>
    exfalso; exact hndead (by simp [treeFilterDFA, treeFilterStep, treeFilterStartStep, closeLeft, closeB])
  | expectStart _ =>
    exfalso; exact hndead (by simp [treeFilterDFA, treeFilterStep, treeFilterStartStep, closeLeft, closeB])
  | expectCloseTerm _ =>
    exfalso; exact hndead (by simp [treeFilterDFA, treeFilterStep, closeLeft, closeB])
  | expectOpenRight _ =>
    exfalso; exact hndead (by simp [treeFilterDFA, treeFilterStep, closeLeft, closeB])
  | dead => exfalso; exact hndead rfl
  | afterTree X =>
    dsimp only [treeFilterDFA, treeFilterStep, closeLeft, closeB] at hndead ⊢
    rw [Equiv.symm_apply_apply] at hndead ⊢
    dsimp only at hndead ⊢
    split_ifs at hndead with hEq
    · exact ⟨congrArg TreeFilterState.afterTree hEq.symm, by simp [hEq]⟩
    · exact (hndead rfl).elim

/-- Helper: only `.afterTree (C.binRules[r]).2.2` has a non-dead transition on `closeRight C r`. -/
private theorem step_closeRight_ne_dead {T N : Type} [DecidableEq N] (C : CNFGrammar T N)
    (r : Fin C.binRules.length) (s : TreeFilterState C)
    (hndead : (treeFilterDFA C).step s (closeRight C r) ≠ .dead) :
    s = .afterTree (C.binRules[r.val]'r.isLt).2.2 ∧
    (treeFilterDFA C).step s (closeRight C r) = .afterTree (C.binRules[r.val]'r.isLt).1 := by
  cases s with
  | init =>
    exfalso; exact hndead (by simp [treeFilterDFA, treeFilterStep, treeFilterStartStep, closeRight, closeB])
  | expectStart _ =>
    exfalso; exact hndead (by simp [treeFilterDFA, treeFilterStep, treeFilterStartStep, closeRight, closeB])
  | expectCloseTerm _ =>
    exfalso; exact hndead (by simp [treeFilterDFA, treeFilterStep, closeRight, closeB])
  | expectOpenRight _ =>
    exfalso; exact hndead (by simp [treeFilterDFA, treeFilterStep, closeRight, closeB])
  | dead => exfalso; exact hndead rfl
  | afterTree X =>
    dsimp only [treeFilterDFA, treeFilterStep, closeRight, closeB] at hndead ⊢
    rw [Equiv.symm_apply_apply] at hndead ⊢
    dsimp only at hndead ⊢
    split_ifs at hndead with hEq
    · exact ⟨congrArg TreeFilterState.afterTree hEq.symm, by simp [hEq]⟩
    · exact (hndead rfl).elim

/-- **Soundness & Unique Parse-Tree Reconstruction (`decodeParseTree_exists`):** Any nonempty Dyck
word `u` driving `treeFilterDFA C` from `.expectStart A` to `.afterTree A'` satisfies `A' = A`
and equals `bracketWord t` for a valid parse tree `t : CNFParseTree C A`. -/
theorem decodeParseTree_exists {T N : Type} [DecidableEq N] (C : CNFGrammar T N) :
    ∀ (n : ℕ) (u : List (Bracket (bracketCount C))),
      u.length = n →
      ∀ (A A' : N),
        u ≠ [] →
        Dyck (bracketCount C) u →
        (treeFilterDFA C).evalFrom (.expectStart A) u = .afterTree A' →
        A' = A ∧ ∃ t : CNFParseTree C A, u = bracketWord t := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro u hlen A A' hne hdyck heval
    obtain ⟨idx, u₁, u₂, rfl, hdyck1, hdyck2⟩ := dyck_prime_decomp hdyck hne
    rw [List.cons_append, DFA.evalFrom_cons] at heval
    cases hslot : (slotEquivFin C).symm idx with
    | inl r =>
      have hidx : idx = slotEquivFin C (Sum.inl r) := ((slotEquivFin C).symm_apply_eq).mp hslot
      subst hidx
      have hstep1 : (treeFilterDFA C).step (.expectStart A) (openTerm C r) =
          if (C.termRules[r.val]'r.isLt).1 = A then .expectCloseTerm r else .dead := by
        simp [treeFilterDFA, treeFilterStep, treeFilterStartStep, openTerm, openB]
      change (treeFilterDFA C).evalFrom
          ((treeFilterDFA C).step (.expectStart A) (openTerm C r))
          (u₁ ++ closeTerm C r :: u₂) = .afterTree A' at heval
      rw [hstep1] at heval
      split_ifs at heval with hA
      · have hu1_ndead : (treeFilterDFA C).evalFrom (.expectCloseTerm r) u₁ ≠ .dead := by
          intro hdead
          rw [DFA.evalFrom_of_append, hdead, treeFilterDFA_evalFrom_dead] at heval
          cases heval
        have hu1_nil := dyck_expectCloseTerm_eq_nil C hdyck1 hu1_ndead
        subst hu1_nil
        simp only [List.nil_append, DFA.evalFrom_cons] at heval
        have hstep2 : (treeFilterDFA C).step (.expectCloseTerm r) (closeTerm C r) =
            .afterTree (C.termRules[r.val]'r.isLt).1 := by
          simp [treeFilterDFA, treeFilterStep, closeTerm, closeB]
        rw [hstep2] at heval
        have hu2_ndead : (treeFilterDFA C).evalFrom
            (.afterTree (C.termRules[r.val]'r.isLt).1) u₂ ≠ .dead := by
          intro hdead; rw [hdead] at heval; cases heval
        have hu2_nil := dyck_afterTree_eq_nil C hdyck2 hu2_ndead
        subst hu2_nil
        simp only [DFA.evalFrom_nil, TreeFilterState.afterTree.injEq] at heval
        subst hA
        exact ⟨heval.symm, CNFParseTree.leaf r, rfl⟩
      · rw [treeFilterDFA_evalFrom_dead] at heval; cases heval
    | inr p =>
      rcases p with ⟨r, b⟩
      cases b with
      | true =>
        have hidx : idx = slotEquivFin C (Sum.inr (r, true)) :=
          ((slotEquivFin C).symm_apply_eq).mp hslot
        subst hidx
        have hstep1 : (treeFilterDFA C).step (.expectStart A) (openRight C r) = .dead := by
          simp [treeFilterDFA, treeFilterStep, treeFilterStartStep, openRight, openB]
        change (treeFilterDFA C).evalFrom
            ((treeFilterDFA C).step (.expectStart A) (openRight C r)) _ = .afterTree A' at heval
        rw [hstep1, treeFilterDFA_evalFrom_dead] at heval
        cases heval
      | false =>
        have hidx : idx = slotEquivFin C (Sum.inr (r, false)) :=
          ((slotEquivFin C).symm_apply_eq).mp hslot
        subst hidx
        have hstep1 : (treeFilterDFA C).step (.expectStart A) (openLeft C r) =
            if (C.binRules[r.val]'r.isLt).1 = A then
              .expectStart (C.binRules[r.val]'r.isLt).2.1
            else .dead := by
          simp [treeFilterDFA, treeFilterStep, treeFilterStartStep, openLeft, openB]
        change (treeFilterDFA C).evalFrom
            ((treeFilterDFA C).step (.expectStart A) (openLeft C r))
            (u₁ ++ closeLeft C r :: u₂) = .afterTree A' at heval
        rw [hstep1] at heval
        split_ifs at heval with hA
        · rw [DFA.evalFrom_of_append, DFA.evalFrom_cons] at heval
          have hstepL_ndead :
              (treeFilterDFA C).step
                ((treeFilterDFA C).evalFrom (.expectStart (C.binRules[r.val]'r.isLt).2.1) u₁)
                (closeLeft C r) ≠ .dead := by
            intro hdead; rw [hdead, treeFilterDFA_evalFrom_dead] at heval; cases heval
          obtain ⟨heval1, hstepL⟩ := step_closeLeft_ne_dead C r _ hstepL_ndead
          rw [hstepL] at heval
          have hu1_ne : u₁ ≠ [] := by
            intro hnil; subst hnil; simp at heval1
          have hlen1 : u₁.length < n := by
            simp only [List.length_cons, List.length_append] at hlen; omega
          obtain ⟨_, tL, rfl⟩ := ih u₁.length hlen1 u₁ rfl
            (C.binRules[r.val]'r.isLt).2.1 (C.binRules[r.val]'r.isLt).2.1
            hu1_ne hdyck1 heval1
          have hu2_ne : u₂ ≠ [] := by
            intro hnil; subst hnil; simp at heval
          obtain ⟨idx₂, u₃, u₄, rfl, hdyck3, hdyck4⟩ := dyck_prime_decomp hdyck2 hu2_ne
          rw [List.cons_append, DFA.evalFrom_cons] at heval
          have hstepR_open : idx₂ = slotEquivFin C (Sum.inr (r, true)) := by
            cases hslot2 : (slotEquivFin C).symm idx₂ with
            | inl _ =>
              have hdead : (treeFilterDFA C).step (.expectOpenRight r) (openB idx₂) = .dead := by
                simp [treeFilterDFA, treeFilterStep, openB, hslot2]
              rw [hdead, treeFilterDFA_evalFrom_dead] at heval; cases heval
            | inr p₂ =>
              rcases p₂ with ⟨r₂, b₂⟩
              cases b₂ with
              | false =>
                have hdead : (treeFilterDFA C).step (.expectOpenRight r) (openB idx₂) = .dead := by
                  simp [treeFilterDFA, treeFilterStep, openB, hslot2]
                rw [hdead, treeFilterDFA_evalFrom_dead] at heval; cases heval
              | true =>
                by_cases hrEq : r₂ = r
                · subst hrEq; exact ((slotEquivFin C).symm_apply_eq).mp hslot2
                · have hdead : (treeFilterDFA C).step (.expectOpenRight r) (openB idx₂) = .dead := by
                    simp [treeFilterDFA, treeFilterStep, openB, hslot2, hrEq]
                  rw [hdead, treeFilterDFA_evalFrom_dead] at heval; cases heval
          subst hstepR_open
          have hopenR : (treeFilterDFA C).step (.expectOpenRight r) (openRight C r) =
              .expectStart (C.binRules[r.val]'r.isLt).2.2 := by
            simp [treeFilterDFA, treeFilterStep, openRight, openB]
          change (treeFilterDFA C).evalFrom
              ((treeFilterDFA C).step (.expectOpenRight r) (openRight C r))
              (u₃ ++ closeRight C r :: u₄) = .afterTree A' at heval
          rw [hopenR, DFA.evalFrom_of_append, DFA.evalFrom_cons] at heval
          have hstepR_ndead :
              (treeFilterDFA C).step
                ((treeFilterDFA C).evalFrom (.expectStart (C.binRules[r.val]'r.isLt).2.2) u₃)
                (closeRight C r) ≠ .dead := by
            intro hdead; rw [hdead, treeFilterDFA_evalFrom_dead] at heval; cases heval
          obtain ⟨heval3, hstepR⟩ := step_closeRight_ne_dead C r _ hstepR_ndead
          rw [hstepR] at heval
          have hu3_ne : u₃ ≠ [] := by
            intro hnil; subst hnil; simp at heval3
          have hlen3 : u₃.length < n := by
            simp only [List.length_cons, List.length_append] at hlen; omega
          obtain ⟨_, tR, rfl⟩ := ih u₃.length hlen3 u₃ rfl
            (C.binRules[r.val]'r.isLt).2.2 (C.binRules[r.val]'r.isLt).2.2
            hu3_ne hdyck3 heval3
          have hu4_ndead : (treeFilterDFA C).evalFrom
              (.afterTree (C.binRules[r.val]'r.isLt).1) u₄ ≠ .dead := by
            intro hdead; rw [hdead] at heval; cases heval
          have hu4_nil := dyck_afterTree_eq_nil C hdyck4 hu4_ndead
          subst hu4_nil
          simp only [DFA.evalFrom_nil, TreeFilterState.afterTree.injEq] at heval
          subst hA
          refine ⟨heval.symm, CNFParseTree.branch r tL tR, ?_⟩
          simp [bracketWord, openLeft, closeLeft, openRight, closeRight, List.append_assoc]
        · rw [treeFilterDFA_evalFrom_dead] at heval; cases heval

/-- **Exact Bidirectional Parse-Tree Characterization (`cs63_dyck_inter_reg_iff_parse_tree`):**
A bracket word `u` lies in `DyckLang (bracketCount C) ⊓ (treeFilterDFA C).accepts` iff either
`u = []` (when `C.acceptsEmpty = true`) or `u = bracketWord t` for a valid parse tree
`t : CNFParseTree C C.start`. -/
theorem cs63_dyck_inter_reg_iff_parse_tree {T N : Type} [DecidableEq N] (C : CNFGrammar T N)
    (u : List (Bracket (bracketCount C))) :
    u ∈ DyckLang (bracketCount C) ⊓ (treeFilterDFA C).accepts ↔
      (u = [] ∧ C.acceptsEmpty = true) ∨ ∃ t : CNFParseTree C C.start, u = bracketWord t := by
  rw [Language.mem_inf]
  constructor
  · rintro ⟨hdyck, hacc⟩
    cases u with
    | nil =>
      rw [DFA.mem_accepts] at hacc
      simp only [DFA.eval, DFA.evalFrom_nil, treeFilterDFA, Set.mem_ofPred_eq] at hacc
      rcases hacc with h | ⟨hEmpty, _⟩
      · cases h
      · exact Or.inl ⟨rfl, hEmpty⟩
    | cons b u' =>
      right
      rw [DFA.mem_accepts] at hacc
      change (treeFilterDFA C).evalFrom .init (b :: u') ∈ (treeFilterDFA C).accept at hacc
      have hne_init := treeFilterDFA_evalFrom_ne_init C .init (b :: u') (by simp)
      rcases hacc with hEq | ⟨_, hEq⟩
      · rw [treeFilterDFA_evalFrom_init_cons] at hEq
        exact (decodeParseTree_exists C (b :: u').length (b :: u') rfl C.start C.start
          (by simp) hdyck hEq).2
      · exact (hne_init hEq).elim
  · rintro (⟨rfl, hEmpty⟩ | ⟨t, rfl⟩)
    · refine ⟨Dyck.nil, ?_⟩
      rw [DFA.mem_accepts]
      simp [DFA.eval, treeFilterDFA, hEmpty]
    · exact ⟨bracketWord_mem_dyck t, bracketWord_mem_treeFilterDFA t⟩

/-- **Exact CNF Language Representation (`cs63_cnf_lang_eq_hom_dyck_inter_treeFilter`):**
For every start-separated `CNFGrammar T N`, its language equals the strictly erasing homomorphic
image of `DyckLang (bracketCount C) ⊓ (treeFilterDFA C).accepts` under `bracketHom C`. -/
theorem cs63_cnf_lang_eq_hom_dyck_inter_treeFilter {T N : Type} [DecidableEq N]
    (C : CNFGrammar T N) (hsep : C.StartSeparated) :
    C.toCFG.lang =
      homWord (bracketHom C) '' (DyckLang (bracketCount C) ⊓ (treeFilterDFA C).accepts) := by
  ext w
  rw [mem_toCFG_lang_iff_parseTree C hsep]
  change (w = [] ∧ C.acceptsEmpty = true) ∨ (∃ t : CNFParseTree C C.start, t.yield = w) ↔
    ∃ u, u ∈ DyckLang (bracketCount C) ⊓ (treeFilterDFA C).accepts ∧
      homWord (bracketHom C) u = w
  constructor
  · rintro (⟨rfl, hEmpty⟩ | ⟨t, rfl⟩)
    · exact ⟨[], (cs63_dyck_inter_reg_iff_parse_tree C []).mpr (Or.inl ⟨rfl, hEmpty⟩), rfl⟩
    · exact ⟨bracketWord t,
        (cs63_dyck_inter_reg_iff_parse_tree C (bracketWord t)).mpr (Or.inr ⟨t, rfl⟩),
        homWord_bracketWord_eq_yield t⟩
  · rintro ⟨u, hu, rfl⟩
    rcases (cs63_dyck_inter_reg_iff_parse_tree C u).mp hu with ⟨rfl, hEmpty⟩ | ⟨t, rfl⟩
    · exact Or.inl ⟨rfl, hEmpty⟩
    · exact Or.inr ⟨t, (homWord_bracketWord_eq_yield t).symm⟩

/-- Regularity of `(treeFilterDFA C).accepts` for any finite nonterminal type `N`. -/
theorem treeFilterDFA_accepts_isRegular {T N : Type} [Fintype N] [DecidableEq N]
    (C : CNFGrammar T N) :
    (treeFilterDFA C).accepts.IsRegular :=
  ⟨TreeFilterState C, inferInstance, treeFilterDFA C, rfl⟩

end PNP.CS63ParseTreeBracketEncodingCore
