/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Greib65CFGAndLeftRecCore
import Mathlib.Data.List.GetD

/-!
# Greibach's Normal-Form Transformation and Strict `2`-GNF

This module formalizes both the classical three-phase ordered-nonterminal elimination of
Greibach (1965) and a strict `2`-Greibach Normal Form (`|α| ≤ 2`) transformation via
Chomsky Normal Form and left-corner unfolding:

- S. A. Greibach, *"A New Normal-Form Theorem for Context-Free Phrase Structure Grammars"*,
  *Journal of the ACM* **12**(1):42–52 (January 1965), `doi:10.1145/321250.321254`.

## Main Definitions and Results

1. **Ordered-Nonterminal GNF Algorithm (`toGNF`):**
   - **Preprocessing:** `cleanCFG` eliminates `ε`-productions and unit productions while
     preserving `lang G \ {[]}`.
   - **Phase 1 (Forward Triangularization, `phase1Loop`):** Orders the original nonterminals
     `A₀, …, A_{m-1}` (`allNTs (cleanCFG G)`). For `i = 0, …, m - 1`, repeatedly unfolds
     leading `A_j` (`j < i`) and eliminates direct left recursion `A_i → A_i α` via fresh
     auxiliary `aux A_i`, establishing the triangular invariant that every `A_i`-rule begins
     with a terminal or with some `A_k` (`k > i`).
   - **Phase 2 (Backward Substitution, `phase2Loop`):** For `i = m - 1` down to `0`, unfolds
     every leading `A_k` (`k > i`) once so that every original nonterminal's rules begin with
     a terminal.
   - **Phase 3 (Auxiliary Unfolding & Terminal Wrapping, `phase3UnfoldAux`,
     `wrapNonLeadingTerminals`):** Unfolds every leading original nonterminal in auxiliary
     `aux` rules once, then replaces every non-leading terminal `b` by a fresh wrapper
     nonterminal `term b → b`.
   - **Exact Correctness:** `greib65_toGNF_isGNF` (`IsGNF (toGNF G)`) and
     `greib65_toGNF_lang_eq` (`lang (toGNF G) = lang G \ {[]}`).
2. **Strict `2`-GNF (`toGNF2`):**
   - Constructive Chomsky Normal Form (`toCNF`, `toCNF_isCNF`, `lang_toCNF`) followed by the
     left-corner binary transformation (`cnfToGNF2`, `cnfToGNF2_isGNF2`, `lang_cnfToGNF2`),
     yielding `greib65_toGNF2_isGNF2` (`IsGNF2 (toGNF2 G)`, i.e., every rule has the form
     `A → a`, `A → a B`, or `A → a B C`) and `greib65_toGNF2_lang_eq`
     (`lang (toGNF2 G) = lang G \ {[]}`).
-/

namespace PNP.Greib65GreibachTransformCore

open PNP.Greib65CFGAndLeftRecCore

/-! ## Section 1: Working Nonterminal Type and Invariants for Greibach's 3-Phase Algorithm -/

/-- Nonterminals used during Greibach's three-phase transformation: original nonterminals
`orig A`, fresh left-recursion auxiliaries `aux A`, and non-leading terminal wrappers `term a`. -/
inductive GNFNonTerm (N T : Type) where
  -- Original nonterminal from the cleaned input grammar.
  | orig (A : N)
  -- Fresh auxiliary nonterminal introduced when eliminating direct left recursion on `A`.
  | aux (A : N)
  -- Fresh wrapper nonterminal for non-leading terminal symbol `a`.
  | term (a : T)
  deriving DecidableEq, Repr

/-- `GNFNonTerm.orig` is injective. -/
theorem GNFNonTerm.orig_injective {N T : Type} :
    Function.Injective (GNFNonTerm.orig (N := N) (T := T)) := by
  intro A B h
  cases h
  rfl

/-- True iff a sentential form does not begin with an auxiliary nonterminal `.aux _`. -/
def HeadNotAux {N T : Type} (rhs : List (Sym (GNFNonTerm N T) T)) : Prop :=
  ∀ B β, rhs ≠ Sym.nt (.aux B) :: β

/-- True iff a rule's right-hand side begins with a terminal symbol `Sym.tm a`. -/
def StartsWithTm {N T : Type} (rhs : List (Sym N T)) : Prop :=
  ∃ (a : T) (β : List (Sym N T)), rhs = Sym.tm a :: β

/-- Trailing-auxiliary safety invariant: every rule is nonempty, never starts with `.aux _`,
and every `orig`-rule starting with `.orig B` has a nonempty tail that does not start with
`.aux _`. This guarantees that direct left-recursion tails `α` are always nonempty and never
start with `.aux _`. -/
def AuxSafe {N T : Type} (H : GreibCFG (GNFNonTerm N T) T) : Prop :=
  ∀ r ∈ H.rules,
    r.rhs ≠ [] ∧
    HeadNotAux r.rhs ∧
    (∀ A B rest, r.lhs = .orig A → r.rhs = Sym.nt (.orig B) :: rest →
      rest ≠ [] ∧ HeadNotAux rest)

/-- Alphabet-closure invariant at Phase 1 step `k`: every nonterminal in `allNTs H` is either
`.orig A` with `A ∈ order`, or `.aux A` for some `A` at index `< k` in `order`; no `.term _`
appears anywhere in `H`. -/
def AlphaClosed {N T : Type} [DecidableEq N] [DecidableEq T]
    (order : List N) (k : Nat) (H : GreibCFG (GNFNonTerm N T) T) : Prop :=
  ∀ X ∈ allNTs H,
    match X with
    | .orig A => A ∈ order
    | .aux A => ∃ j < k, order[j]? = some A
    | .term _ => False

/-- Triangularity invariant for original nonterminals at indices `< k`: every rule of
`orig A` with `order.idxOf A < k` begins either with a terminal or with `orig B` of strictly
greater index `order.idxOf A < order.idxOf B`. -/
def TriangularUpTo {N T : Type} [DecidableEq N]
    (order : List N) (k : Nat) (H : GreibCFG (GNFNonTerm N T) T) : Prop :=
  ∀ r ∈ H.rules, ∀ A : N,
    r.lhs = .orig A → order.idxOf A < k →
      StartsWithTm r.rhs ∨
      ∃ (B : N) (β : List (Sym (GNFNonTerm N T) T)),
        r.rhs = Sym.nt (.orig B) :: β ∧ order.idxOf A < order.idxOf B

/-- Combined Phase 1 invariant after processing the first `k` nonterminals of `order`. -/
def Phase1Inv {N T : Type} [DecidableEq N] [DecidableEq T]
    (order : List N) (k : Nat) (H : GreibCFG (GNFNonTerm N T) T) : Prop :=
  AlphaClosed order k H ∧ AuxSafe H ∧ TriangularUpTo order k H

/-- Helper: every nonterminal occurring in `unfoldLeading p H` already occurs in `allNTs H`. -/
theorem allNTs_unfoldLeading_subset {N T : Type} [DecidableEq N] [DecidableEq T]
    {p : Rule N T → Bool} {H : GreibCFG N T} {X : N}
    (hX : X ∈ allNTs (unfoldLeading p H)) : X ∈ allNTs H := by
  simp only [allNTs, unfoldLeading, List.mem_dedup, List.mem_cons] at hX
  rcases hX with rfl | hfm
  · exact start_mem_allNTs H
  · obtain ⟨r', hr', hmem⟩ := List.mem_flatMap.mp hfm
    rcases mem_unfoldLeading_rules_iff.mp hr' with
      ⟨r, hr, _, hreq⟩ | ⟨r, hr, _, ⟨_, hreq⟩ | ⟨B, β, r₂, hrhs, hr₂, _, hreq⟩⟩
    · subst hreq
      rcases List.mem_cons.mp hmem with rfl | hfilt
      · exact lhs_mem_allNTs hr
      · obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hfilt
        cases s with
        | tm _ => simp at hsome
        | nt Y =>
            simp only [Option.some.injEq] at hsome
            subst hsome
            exact rhs_nt_mem_allNTs hr hs
    · subst hreq
      rcases List.mem_cons.mp hmem with rfl | hfilt
      · exact lhs_mem_allNTs hr
      · obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hfilt
        cases s with
        | tm _ => simp at hsome
        | nt Y =>
            simp only [Option.some.injEq] at hsome
            subst hsome
            exact rhs_nt_mem_allNTs hr hs
    · subst hreq
      rcases List.mem_cons.mp hmem with hXeq | hfilt
      · rw [hXeq]; dsimp only; exact lhs_mem_allNTs hr
      · obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hfilt
        cases s with
        | tm _ => simp at hsome
        | nt Y =>
            simp only [Option.some.injEq] at hsome
            subst hsome
            rcases List.mem_append.mp hs with hs1 | hs2
            · exact rhs_nt_mem_allNTs hr₂ hs1
            · exact rhs_nt_mem_allNTs hr (by rw [hrhs]; exact List.mem_cons_of_mem _ hs2)

/-- `unfoldLeading` preserves `AlphaClosed` unconditionally. -/
theorem alphaClosed_unfoldLeading {N T : Type} [DecidableEq N] [DecidableEq T]
    {order : List N} {k : Nat} {p : Rule (GNFNonTerm N T) T → Bool}
    {H : GreibCFG (GNFNonTerm N T) T} (hc : AlphaClosed order k H) :
    AlphaClosed order k (unfoldLeading p H) :=
  fun X hX => hc X (allNTs_unfoldLeading_subset hX)

/-- `unfoldLeading` preserves `AuxSafe` whenever `AlphaClosed` holds (so no `.term` leads). -/
theorem auxSafe_unfoldLeading {N T : Type} [DecidableEq N] [DecidableEq T]
    {order : List N} {k : Nat} {p : Rule (GNFNonTerm N T) T → Bool}
    {H : GreibCFG (GNFNonTerm N T) T}
    (hc : AlphaClosed order k H) (haux : AuxSafe H) :
    AuxSafe (unfoldLeading p H) := by
  intro r' hr'
  rcases mem_unfoldLeading_rules_iff.mp hr' with
    ⟨r, hr, _, hreq⟩ | ⟨r, hr, _, ⟨_, hreq⟩ | ⟨B, β, r₂, hrhs, hr₂, hB, hreq⟩⟩
  · subst hreq; exact haux r' hr
  · subst hreq; exact haux r' hr
  · subst hreq
    obtain ⟨hr₂_ne, hr₂_head, hr₂_orig⟩ := haux r₂ hr₂
    have hB_orig : ∃ B₀, B = .orig B₀ := by
      have hBm : B ∈ allNTs H := rhs_nt_mem_allNTs hr (by rw [hrhs]; exact List.mem_cons_self ..)
      have hBc := hc B hBm
      cases B with
      | orig B₀ => exact ⟨B₀, rfl⟩
      | aux C => exact absurd hrhs ((haux r hr).2.1 C β)
      | term _ => exact False.elim hBc
    obtain ⟨B₀, rfl⟩ := hB_orig
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      exact hr₂_ne (List.append_eq_nil_iff.mp hnil).1
    · intro C δ heq
      cases hγ : r₂.rhs with
      | nil => exact hr₂_ne hγ
      | cons s γ' =>
          rw [hγ, List.cons_append] at heq
          injection heq with hs _
          exact hr₂_head C γ' (by rw [hγ, hs])
    · intro A D rest hlhs heq
      cases hγ : r₂.rhs with
      | nil => exact absurd hγ hr₂_ne
      | cons s γ' =>
          rw [hγ, List.cons_append] at heq
          injection heq with hs hrest
          have hγ' : r₂.rhs = Sym.nt (.orig D) :: γ' := by rw [hγ, hs]
          obtain ⟨hγ'_ne, hγ'_head⟩ := hr₂_orig B₀ D γ' hB hγ'
          subst hrest
          refine ⟨fun hnil => hγ'_ne (List.append_eq_nil_iff.mp hnil).1, ?_⟩
          intro E δ heq2
          cases hγ'c : γ' with
          | nil => exact hγ'_ne hγ'c
          | cons s' γ'' =>
              rw [hγ'c, List.cons_append] at heq2
              injection heq2 with hs' _
              exact hγ'_head E γ'' (by rw [hγ'c, hs'])

/-! ## Section 2: Phase 1 — Forward Triangularization -/

/-- Predicate selecting rules with LHS `orig A` whose RHS starts with `Sym.nt (orig B)`. -/
def isRuleLeadingOrig {N T : Type} [DecidableEq N] [DecidableEq T] (A B : N)
    (r : Rule (GNFNonTerm N T) T) : Bool :=
  decide (r.lhs = .orig A) &&
    match r.rhs with
    | Sym.nt (.orig C) :: _ => decide (C = B)
    | _ => false

/-- Inner loop of Phase 1 for nonterminal `A = order[k]`: sequentially unfolds leading
`orig order[0], …, orig order[j-1]` from all rules of `orig A`. -/
def phase1Inner {N T : Type} [DecidableEq N] [DecidableEq T]
    (order : List N) (A : N) : Nat → GreibCFG (GNFNonTerm N T) T → GreibCFG (GNFNonTerm N T) T
  | 0, H => H
  | j + 1, H =>
      let H' := phase1Inner order A j H
      match order[j]? with
      | some B => unfoldLeading (isRuleLeadingOrig A B) H'
      | none => H'

/-- `phase1Inner` preserves the generated language identically. -/
theorem lang_phase1Inner {N T : Type} [DecidableEq N] [DecidableEq T]
    (order : List N) (A : N) :
    ∀ (j : Nat) (H : GreibCFG (GNFNonTerm N T) T),
      lang (phase1Inner order A j H) = lang H
  | 0, _ => rfl
  | j + 1, H => by
      dsimp only [phase1Inner]
      cases order[j]? with
      | none => exact lang_phase1Inner order A j H
      | some B => rw [lang_unfoldLeading, lang_phase1Inner order A j H]

/-- Invariant maintained across `phase1Inner`: preserves `Phase1Inv order k` and guarantees
that every rule of `orig A` (`A = order[k]`) starts with a terminal or `orig B` of index `≥ j`. -/
theorem phase1Inner_inv {N T : Type} [DecidableEq N] [DecidableEq T]
    {order : List N} (hnodup : order.Nodup) {k : Nat} (hk : k < order.length)
    (H : GreibCFG (GNFNonTerm N T) T) (hinv : Phase1Inv order k H) :
    ∀ (j : Nat), j ≤ k →
      let H' := phase1Inner order (order[k]) j H
      Phase1Inv order k H' ∧
      ∀ r ∈ H'.rules, r.lhs = .orig (order[k]) →
        StartsWithTm r.rhs ∨
        ∃ (B : N) (β : List (Sym (GNFNonTerm N T) T)),
          r.rhs = Sym.nt (.orig B) :: β ∧ j ≤ order.idxOf B := by
  intro j
  induction j with
  | zero =>
      intro _
      refine ⟨hinv, fun r hr hlhs => ?_⟩
      obtain ⟨hclosed, haux, _⟩ := hinv
      obtain ⟨hne, hhead, _⟩ := haux r hr
      cases hrhs : r.rhs with
      | nil => exact absurd hrhs hne
      | cons s β =>
          cases s with
          | tm a => exact Or.inl ⟨a, β, rfl⟩
          | nt X =>
              have hXm : X ∈ allNTs H := rhs_nt_mem_allNTs hr (by rw [hrhs]; exact List.mem_cons_self ..)
              have hXc := hclosed X hXm
              cases X with
              | orig B => exact Or.inr ⟨B, β, rfl, Nat.zero_le _⟩
              | aux C => exact absurd hrhs (hhead C β)
              | term _ => exact False.elim hXc
  | succ j ih =>
      intro hjk
      obtain ⟨⟨hclosed, haux, htri⟩, hge⟩ := ih (by omega)
      set H' := phase1Inner order (order[k]) j H
      have hjlt : j < order.length := by omega
      have hget : order[j]? = some (order[j]) := List.getElem?_eq_getElem hjlt
      have hstep_eq : phase1Inner order (order[k]) (j + 1) H =
          unfoldLeading (isRuleLeadingOrig (order[k]) (order[j])) H' := by
        simp [phase1Inner, hget, H']
      rw [hstep_eq]
      have hidx_j : order.idxOf (order[j]) = j := hnodup.idxOf_getElem j hjlt
      have hidx_k : order.idxOf (order[k]) = k := hnodup.idxOf_getElem k hk
      refine ⟨⟨alphaClosed_unfoldLeading hclosed, auxSafe_unfoldLeading hclosed haux, ?_⟩, ?_⟩
      · -- TriangularUpTo order k is untouched for all A with idxOf A < k (since A ≠ order[k]).
        intro r' hr' A hlhs hAlt
        rcases mem_unfoldLeading_rules_iff.mp hr' with
          ⟨r, hr, _, hreq⟩ | ⟨r, _, hp, ⟨_, hreq⟩ | ⟨_, _, _, _, _, _, hreq⟩⟩
        · subst hreq; exact htri r' hr A hlhs hAlt
        · subst hreq
          simp only [isRuleLeadingOrig, Bool.and_eq_true, decide_eq_true_eq] at hp
          have hAeq : A = order[k] := GNFNonTerm.orig_injective (hlhs.symm.trans hp.1)
          rw [hAeq, hidx_k] at hAlt
          omega
        · subst hreq
          simp only [isRuleLeadingOrig, Bool.and_eq_true, decide_eq_true_eq] at hp
          have hAeq : A = order[k] := GNFNonTerm.orig_injective (hlhs.symm.trans hp.1)
          rw [hAeq, hidx_k] at hAlt
          omega
      · -- For r'.lhs = orig order[k], every rule now starts with terminal or orig B with j+1 ≤ idxOf B.
        intro r' hr' hlhs
        rcases mem_unfoldLeading_rules_iff.mp hr' with
          ⟨r, hr, hp, hreq⟩ | ⟨r, hr, hp, ⟨hnot, hreq⟩ | ⟨X, β, r₂, hrhs, hr₂, hX, hreq⟩⟩
        · subst hreq
          rcases hge r' hr hlhs with htm | ⟨B, β, hrhs, hBge⟩
          · exact Or.inl htm
          · right
            refine ⟨B, β, hrhs, ?_⟩
            by_cases hBj : order.idxOf B = j
            · exfalso
              have hBm : B ∈ order := hclosed (.orig B)
                (rhs_nt_mem_allNTs hr (by rw [hrhs]; exact List.mem_cons_self ..))
              have hBeq : B = order[j] := by
                have hlt : order.idxOf B < order.length := List.idxOf_lt_length_iff.mpr hBm
                have hgetB := List.getElem_idxOf hlt
                simpa [hBj] using hgetB.symm
              simp only [isRuleLeadingOrig, hlhs, hrhs, hBeq, decide_true, Bool.and_self] at hp
              cases hp
            · omega
        · subst hreq
          rcases hge r' hr hlhs with htm | ⟨B, β, hrhs, _⟩
          · exact Or.inl htm
          · exact absurd hrhs (hnot (.orig B) β)
        · subst hreq
          simp only [isRuleLeadingOrig, Bool.and_eq_true, decide_eq_true_eq] at hp
          rw [hrhs] at hp
          have hXeq : X = .orig (order[j]) := by
            cases X with
            | orig C =>
                dsimp only at hp
                rw [of_decide_eq_true hp.2]
            | aux _ => simp at hp
            | term _ => simp at hp
          subst hXeq
          rcases htri r₂ hr₂ (order[j]) hX (by omega) with ⟨a, γ, hγ⟩ | ⟨C, γ, hγ, hClt⟩
          · exact Or.inl ⟨a, γ ++ β, by simp [hγ]⟩
          · exact Or.inr ⟨C, γ ++ β, by simp [hγ], by omega⟩

/-- One outer Phase 1 step at index `k`: unfolds leading `orig order[j]` (`j < k`) in
`orig order[k]` and then eliminates direct left recursion via `aux order[k]`. -/
def phase1Step {N T : Type} [DecidableEq N] [DecidableEq T]
    (order : List N) (k : Nat) (H : GreibCFG (GNFNonTerm N T) T) :
    GreibCFG (GNFNonTerm N T) T :=
  match order[k]? with
  | some A => elimDirectLeftRec (.orig A) (.aux A) (phase1Inner order A k H)
  | none => H

/-- Outer Phase 1 loop across indices `0, …, k - 1`. -/
def phase1Loop {N T : Type} [DecidableEq N] [DecidableEq T]
    (order : List N) : Nat → GreibCFG (GNFNonTerm N T) T → GreibCFG (GNFNonTerm N T) T
  | 0, H => H
  | k + 1, H => phase1Step order k (phase1Loop order k H)

/-- Helper: `aux (order[k])` is fresh in any grammar satisfying `AlphaClosed order k H`. -/
theorem aux_fresh_of_alphaClosed {N T : Type} [DecidableEq N] [DecidableEq T]
    {order : List N} (hnodup : order.Nodup) {k : Nat} (hk : k < order.length)
    {H : GreibCFG (GNFNonTerm N T) T} (hc : AlphaClosed order k H) :
    GNFNonTerm.aux (order[k]) ∉ allNTs H := by
  intro hmem
  obtain ⟨j, hjlt, hget⟩ := hc (.aux (order[k])) hmem
  have hjlen : j < order.length := by omega
  rw [List.getElem?_eq_getElem hjlen, Option.some.injEq] at hget
  have hjeq : j = k := (List.Nodup.getElem_inj_iff hnodup).mp hget
  omega

/-- Helper: `elimDirectLeftRec (.orig A) (.aux A)` advances `AlphaClosed` from `k` to `k + 1`. -/
theorem alphaClosed_elimDirectLeftRec {N T : Type} [DecidableEq N] [DecidableEq T]
    {order : List N} {k : Nat} (hk : k < order.length)
    {H : GreibCFG (GNFNonTerm N T) T} (hc : AlphaClosed order k H) :
    AlphaClosed order (k + 1) (elimDirectLeftRec (.orig (order[k])) (.aux (order[k])) H) := by
  set A := order[k]
  intro X hX
  have lift : ∀ Y ∈ allNTs H,
      match Y with
      | .orig C => C ∈ order
      | .aux C => ∃ j < k + 1, order[j]? = some C
      | .term _ => False := by
    intro Y hY
    have hYc := hc Y hY
    cases Y with
    | orig C => exact hYc
    | aux C =>
        obtain ⟨j, hj, hget⟩ := hYc
        exact ⟨j, by omega, hget⟩
    | term _ => exact hYc
  have hauxA : match (GNFNonTerm.aux A : GNFNonTerm N T) with
      | .orig C => C ∈ order
      | .aux C => ∃ j < k + 1, order[j]? = some C
      | .term _ => False :=
    ⟨k, Nat.lt_succ_self k, List.getElem?_eq_getElem hk⟩
  simp only [allNTs, elimDirectLeftRec, List.mem_dedup, List.mem_cons] at hX
  rcases hX with rfl | hfm
  · exact lift H.start (start_mem_allNTs H)
  · obtain ⟨r, hr, hmem⟩ := List.mem_flatMap.mp hfm
    rcases mem_elimDirectLeftRec_rules_iff.mp hr with
      ⟨hrH, _⟩ | ⟨β, hβH, _, hreq⟩ | ⟨α, hαH, hreq⟩
    · rcases List.mem_cons.mp hmem with rfl | hfilt
      · exact lift r.lhs (lhs_mem_allNTs hrH)
      · obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hfilt
        cases s with
        | tm _ => simp at hsome
        | nt Y =>
            simp only [Option.some.injEq] at hsome
            subst hsome
            exact lift Y (rhs_nt_mem_allNTs hrH hs)
    · rcases hreq with rfl | rfl
      · rcases List.mem_cons.mp hmem with rfl | hfilt
        · exact lift (.orig A) (lhs_mem_allNTs hβH)
        · obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hfilt
          cases s with
          | tm _ => simp at hsome
          | nt Y =>
              simp only [Option.some.injEq] at hsome
              subst hsome
              exact lift Y (rhs_nt_mem_allNTs hβH hs)
      · rcases List.mem_cons.mp hmem with rfl | hfilt
        · exact lift (.orig A) (lhs_mem_allNTs hβH)
        · obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hfilt
          cases s with
          | tm _ => simp at hsome
          | nt Y =>
              simp only [Option.some.injEq] at hsome
              subst hsome
              rcases List.mem_append.mp hs with hs1 | hs2
              · exact lift Y (rhs_nt_mem_allNTs hβH hs1)
              · rcases List.mem_singleton.mp hs2 with heq
                cases heq
                exact hauxA
    · rcases hreq with rfl | rfl
      · rcases List.mem_cons.mp hmem with rfl | hfilt
        · exact hauxA
        · obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hfilt
          cases s with
          | tm _ => simp at hsome
          | nt Y =>
              simp only [Option.some.injEq] at hsome
              subst hsome
              exact lift Y (rhs_nt_mem_allNTs hαH (List.mem_cons_of_mem _ hs))
      · rcases List.mem_cons.mp hmem with rfl | hfilt
        · exact hauxA
        · obtain ⟨s, hs, hsome⟩ := List.mem_filterMap.mp hfilt
          cases s with
          | tm _ => simp at hsome
          | nt Y =>
              simp only [Option.some.injEq] at hsome
              subst hsome
              rcases List.mem_append.mp hs with hs1 | hs2
              · exact lift Y (rhs_nt_mem_allNTs hαH (List.mem_cons_of_mem _ hs1))
              · rcases List.mem_singleton.mp hs2 with heq
                cases heq
                exact hauxA

/-- Helper: `elimDirectLeftRec (.orig A) (.aux A)` preserves `AuxSafe`. -/
theorem auxSafe_elimDirectLeftRec {N T : Type} [DecidableEq N] [DecidableEq T]
    {A : N} {H : GreibCFG (GNFNonTerm N T) T} (haux : AuxSafe H) :
    AuxSafe (elimDirectLeftRec (.orig A) (.aux A) H) := by
  intro r hr
  rcases mem_elimDirectLeftRec_rules_iff.mp hr with
    ⟨hrH, _⟩ | ⟨β, hβH, _, rfl | rfl⟩ | ⟨α, hαH, rfl | rfl⟩
  · exact haux r hrH
  · exact haux (Rule.mk (.orig A) β) hβH
  · obtain ⟨hβ_ne, hβ_head, hβ_orig⟩ := haux (Rule.mk (.orig A) β) hβH
    refine ⟨fun hnil => hβ_ne (List.append_eq_nil_iff.mp hnil).1, ?_, ?_⟩
    · intro C δ heq
      cases hβc : β with
      | nil => exact hβ_ne hβc
      | cons s β' =>
          rw [hβc, List.cons_append] at heq
          injection heq with hs _
          exact hβ_head C β' (by rw [hβc, hs])
    · intro A₀ B rest _ heq
      cases hβc : β with
      | nil => exact absurd hβc hβ_ne
      | cons s β' =>
          rw [hβc, List.cons_append] at heq
          injection heq with hs hrest
          have hβ' : β = Sym.nt (.orig B) :: β' := by rw [hβc, hs]
          obtain ⟨hβ'_ne, hβ'_head⟩ := hβ_orig A B β' rfl hβ'
          subst hrest
          refine ⟨fun hnil => hβ'_ne (List.append_eq_nil_iff.mp hnil).1, ?_⟩
          intro E δ heq2
          cases hβ'c : β' with
          | nil => exact hβ'_ne hβ'c
          | cons s' β'' =>
              rw [hβ'c, List.cons_append] at heq2
              injection heq2 with hs' _
              exact hβ'_head E β'' (by rw [hβ'c, hs'])
  · obtain ⟨_, _, hα_orig⟩ := haux (Rule.mk (.orig A) (Sym.nt (.orig A) :: α)) hαH
    obtain ⟨hα_ne, hα_head⟩ := hα_orig A A α rfl rfl
    exact ⟨hα_ne, hα_head, fun _ _ _ h => by cases h⟩
  · obtain ⟨_, _, hα_orig⟩ := haux (Rule.mk (.orig A) (Sym.nt (.orig A) :: α)) hαH
    obtain ⟨hα_ne, hα_head⟩ := hα_orig A A α rfl rfl
    refine ⟨fun hnil => hα_ne (List.append_eq_nil_iff.mp hnil).1, ?_, fun _ _ _ h => by cases h⟩
    intro C δ heq
    cases hαc : α with
    | nil => exact hα_ne hαc
    | cons s α' =>
        rw [hαc, List.cons_append] at heq
        injection heq with hs _
        exact hα_head C α' (by rw [hαc, hs])

/-- Full correctness of `phase1Loop`: preserves the language identically and establishes
`Phase1Inv order k`. -/
theorem phase1Loop_correct {N T : Type} [DecidableEq N] [DecidableEq T]
    {order : List N} (hnodup : order.Nodup) (H : GreibCFG (GNFNonTerm N T) T)
    (hinv0 : Phase1Inv order 0 H) :
    ∀ (k : Nat), k ≤ order.length →
      lang (phase1Loop order k H) = lang H ∧
      Phase1Inv order k (phase1Loop order k H) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, hinv0⟩
  | succ k ih =>
      intro hk
      have hklt : k < order.length := by omega
      obtain ⟨hlang_k, hinv_k⟩ := ih (by omega)
      set Hk := phase1Loop order k H
      set Ak := order[k]
      have hget : order[k]? = some Ak := List.getElem?_eq_getElem hklt
      have hstep_eq : phase1Loop order (k + 1) H =
          elimDirectLeftRec (.orig Ak) (.aux Ak) (phase1Inner order Ak k Hk) := by
        simp [phase1Loop, phase1Step, hget, Hk, Ak]
      rw [hstep_eq]
      obtain ⟨⟨hclosed', haux', htri'⟩, hge'⟩ :=
        phase1Inner_inv hnodup hklt Hk hinv_k k (le_refl k)
      set Hin := phase1Inner order Ak k Hk
      have hfresh : GNFNonTerm.aux Ak ∉ allNTs Hin :=
        aux_fresh_of_alphaClosed hnodup hklt hclosed'
      have hne : (GNFNonTerm.aux Ak : GNFNonTerm N T) ≠ .orig Ak := by
        intro h; cases h
      have hidx_k : order.idxOf Ak = k := hnodup.idxOf_getElem k hklt
      constructor
      · rw [lang_elimDirectLeftRec hfresh hne, lang_phase1Inner, hlang_k]
      · refine ⟨alphaClosed_elimDirectLeftRec hklt hclosed',
          auxSafe_elimDirectLeftRec haux', ?_⟩
        intro r hr A hlhs hAlt
        rcases mem_elimDirectLeftRec_rules_iff.mp hr with
          ⟨hrIn, hneA⟩ | ⟨β, hβIn, hβnot, rfl | rfl⟩ | ⟨_, _, rfl | rfl⟩
        · have hAne : A ≠ Ak := fun h => hneA (by rw [hlhs, h])
          have hAlt' : order.idxOf A < k := by
            have hAm : A ∈ order := hclosed' (.orig A) (hlhs ▸ lhs_mem_allNTs hrIn)
            by_cases heq : order.idxOf A = k
            · exfalso
              have hltA : order.idxOf A < order.length := List.idxOf_lt_length_iff.mpr hAm
              have hgetA := List.getElem_idxOf hltA
              exact hAne (by simpa [heq, Ak] using hgetA.symm)
            · omega
          exact htri' r hrIn A hlhs hAlt'
        · have hAeq : A = Ak := GNFNonTerm.orig_injective hlhs.symm
          subst hAeq
          rcases hge' (Rule.mk (.orig Ak) β) hβIn rfl with htm | ⟨B, γ, rfl, hBge⟩
          · exact Or.inl htm
          · right
            refine ⟨B, γ, rfl, ?_⟩
            have hBne : B ≠ Ak := fun h => hβnot γ (by rw [h])
            have hBm : B ∈ order := hclosed' (.orig B)
              (rhs_nt_mem_allNTs hβIn (List.mem_cons_self ..))
            have hBidx_ne : order.idxOf B ≠ k := by
              intro heq
              have hltB : order.idxOf B < order.length := List.idxOf_lt_length_iff.mpr hBm
              have hgetB := List.getElem_idxOf hltB
              exact hBne (by simpa [heq, Ak] using hgetB.symm)
            omega
        · have hAeq : A = Ak := GNFNonTerm.orig_injective hlhs.symm
          subst hAeq
          rcases hge' (Rule.mk (.orig Ak) β) hβIn rfl with ⟨a, γ, rfl⟩ | ⟨B, γ, rfl, hBge⟩
          · exact Or.inl ⟨a, γ ++ [Sym.nt (.aux Ak)], rfl⟩
          · right
            refine ⟨B, γ ++ [Sym.nt (.aux Ak)], rfl, ?_⟩
            have hBne : B ≠ Ak := fun h => hβnot γ (by rw [h])
            have hBm : B ∈ order := hclosed' (.orig B)
              (rhs_nt_mem_allNTs hβIn (List.mem_cons_self ..))
            have hBidx_ne : order.idxOf B ≠ k := by
              intro heq
              have hltB : order.idxOf B < order.length := List.idxOf_lt_length_iff.mpr hBm
              have hgetB := List.getElem_idxOf hltB
              exact hBne (by simpa [heq, Ak] using hgetB.symm)
            omega
        · cases hlhs
        · cases hlhs

/-! ## Section 3: Phase 2 (Backward Substitution) & Phase 3 (Aux Unfolding + Wrapping) -/

/-- Predicate selecting all rules whose LHS is `orig A`. -/
def isRuleOfOrig {N T : Type} [DecidableEq N] [DecidableEq T] (A : N)
    (r : Rule (GNFNonTerm N T) T) : Bool :=
  decide (r.lhs = .orig A)

/-- Backward substitution loop: iterates `d = 0, …, order.length - 1`, unfolding rules of
`orig order[order.length - 1 - d]` from back to front so every `orig`-rule starts with a
terminal. -/
def phase2Loop {N T : Type} [DecidableEq N] [DecidableEq T]
    (order : List N) : Nat → GreibCFG (GNFNonTerm N T) T → GreibCFG (GNFNonTerm N T) T
  | 0, H => H
  | d + 1, H =>
      let H' := phase2Loop order d H
      let idx := order.length - 1 - d
      match order[idx]? with
      | some A => unfoldLeading (isRuleOfOrig A) H'
      | none => H'

/-- `phase2Loop` preserves the generated language identically. -/
theorem lang_phase2Loop {N T : Type} [DecidableEq N] [DecidableEq T]
    (order : List N) :
    ∀ (d : Nat) (H : GreibCFG (GNFNonTerm N T) T),
      lang (phase2Loop order d H) = lang H
  | 0, _ => rfl
  | d + 1, H => by
      dsimp only [phase2Loop]
      cases order[order.length - 1 - d]? with
      | none => exact lang_phase2Loop order d H
      | some A => rw [lang_unfoldLeading, lang_phase2Loop order d H]

/-- Phase 2 invariant: after `d` backward steps, `Phase1Inv order (order.length)` still holds
(in fact, `AlphaClosed`, `AuxSafe`, and `TriangularUpTo`), AND every rule of `orig A` with
`order.length - d ≤ order.idxOf A` starts with a terminal. -/
theorem phase2Loop_inv {N T : Type} [DecidableEq N] [DecidableEq T]
    {order : List N} (hnodup : order.Nodup) (H : GreibCFG (GNFNonTerm N T) T)
    (hinv : Phase1Inv order order.length H) :
    ∀ (d : Nat), d ≤ order.length →
      let Hd := phase2Loop order d H
      AlphaClosed order order.length Hd ∧
      AuxSafe Hd ∧
      TriangularUpTo order order.length Hd ∧
      ∀ r ∈ Hd.rules, ∀ A : N,
        r.lhs = .orig A → order.length - d ≤ order.idxOf A → StartsWithTm r.rhs := by
  intro d
  induction d with
  | zero =>
      intro _
      refine ⟨hinv.1, hinv.2.1, hinv.2.2, fun r hr A hlhs hge => ?_⟩
      have hAm : A ∈ order := hinv.1 (.orig A) (hlhs ▸ lhs_mem_allNTs (G := H) hr)
      have hlt : order.idxOf A < order.length := List.idxOf_lt_length_iff.mpr hAm
      omega
  | succ d ih =>
      intro hd
      obtain ⟨hclosed, haux, htri, hterm⟩ := ih (by omega)
      set H' := phase2Loop order d H
      set idx := order.length - 1 - d
      have hidx_lt : idx < order.length := by omega
      have hget : order[idx]? = some (order[idx]) := List.getElem?_eq_getElem hidx_lt
      have hstep_eq : phase2Loop order (d + 1) H =
          unfoldLeading (isRuleOfOrig (order[idx])) H' := by
        simp [phase2Loop, hget, H', idx]
      rw [hstep_eq]
      have hidx_eq : order.idxOf (order[idx]) = idx := hnodup.idxOf_getElem idx hidx_lt
      have hnew_tm : ∀ r' ∈ (unfoldLeading (isRuleOfOrig (order[idx])) H').rules,
          r'.lhs = .orig (order[idx]) → StartsWithTm r'.rhs := by
        intro r' hr' hlhs
        rcases mem_unfoldLeading_rules_iff.mp hr' with
          ⟨r, _, hp, hreq⟩ | ⟨r, hr, hp, ⟨hnot, hreq⟩ | ⟨X, β, r₂, hrhs, hr₂, hX, hreq⟩⟩
        · subst hreq
          simp [isRuleOfOrig, hlhs] at hp
        · subst hreq
          rcases htri r' hr (order[idx]) hlhs (by omega) with htm | ⟨B, β, hrhs, _⟩
          · exact htm
          · exact absurd hrhs (hnot (.orig B) β)
        · subst hreq
          simp only [isRuleOfOrig, decide_eq_true_eq] at hp
          rcases htri r hr (order[idx]) hp (by omega) with ⟨a, γ, hγ⟩ | ⟨B, γ, hγ, hBlt⟩
          · rw [hrhs] at hγ; cases hγ
          · rw [hrhs] at hγ
            injection hγ with hXeq _
            have hXorig : X = .orig B := Sym.nt.inj hXeq
            subst hXorig
            obtain ⟨a, δ, hδ⟩ := hterm r₂ hr₂ B hX (by omega)
            exact ⟨a, δ ++ β, by simp [hδ]⟩
      refine ⟨alphaClosed_unfoldLeading hclosed, auxSafe_unfoldLeading hclosed haux, ?_, ?_⟩
      · intro r' hr' A hlhs hAlt
        by_cases hA : A = order[idx]
        · subst hA; exact Or.inl (hnew_tm r' hr' hlhs)
        · rcases mem_unfoldLeading_rules_iff.mp hr' with
            ⟨r, hr, _, hreq⟩ | ⟨r, _, hp, ⟨_, hreq⟩ | ⟨_, _, _, _, _, _, hreq⟩⟩
          · subst hreq; exact htri r' hr A hlhs hAlt
          · subst hreq
            simp only [isRuleOfOrig, decide_eq_true_eq] at hp
            exact absurd (GNFNonTerm.orig_injective (hlhs.symm.trans hp)) hA
          · subst hreq
            simp only [isRuleOfOrig, decide_eq_true_eq] at hp
            exact absurd (GNFNonTerm.orig_injective (hlhs.symm.trans hp)) hA
      · intro r' hr' A hlhs hge
        by_cases hA : A = order[idx]
        · subst hA; exact hnew_tm r' hr' hlhs
        · have hAgt : order.length - d ≤ order.idxOf A := by
            have hAm : A ∈ order :=
              (alphaClosed_unfoldLeading hclosed) (.orig A) (hlhs ▸ lhs_mem_allNTs hr')
            have hAne_idx : order.idxOf A ≠ idx := by
              intro heq
              have hltA : order.idxOf A < order.length := List.idxOf_lt_length_iff.mpr hAm
              have hgetA := List.getElem_idxOf hltA
              exact hA (by simpa [heq] using hgetA.symm)
            omega
          rcases mem_unfoldLeading_rules_iff.mp hr' with
            ⟨r, hr, _, hreq⟩ | ⟨r, _, hp, ⟨_, hreq⟩ | ⟨_, _, _, _, _, _, hreq⟩⟩
          · subst hreq; exact hterm r' hr A hlhs hAgt
          · subst hreq
            simp only [isRuleOfOrig, decide_eq_true_eq] at hp
            exact absurd (GNFNonTerm.orig_injective (hlhs.symm.trans hp)) hA
          · subst hreq
            simp only [isRuleOfOrig, decide_eq_true_eq] at hp
            exact absurd (GNFNonTerm.orig_injective (hlhs.symm.trans hp)) hA

/-- Predicate selecting all rules whose LHS is an auxiliary nonterminal `.aux _`. -/
def isRuleOfAux {N T : Type} (r : Rule (GNFNonTerm N T) T) : Bool :=
  match r.lhs with
  | .aux _ => true
  | _ => false

/-- Phase 3a: unfolds leading original nonterminals in all auxiliary `aux` rules once. -/
def phase3UnfoldAux {N T : Type} [DecidableEq N] [DecidableEq T]
    (H : GreibCFG (GNFNonTerm N T) T) : GreibCFG (GNFNonTerm N T) T :=
  unfoldLeading isRuleOfAux H

/-- After `phase3UnfoldAux`, every rule in the entire grammar starts with a terminal,
`AlphaClosed` still holds (so no `.term _` appears yet), and the language is unchanged. -/
theorem phase3UnfoldAux_correct {N T : Type} [DecidableEq N] [DecidableEq T]
    {order : List N} {H : GreibCFG (GNFNonTerm N T) T}
    (hclosed : AlphaClosed order order.length H) (haux : AuxSafe H)
    (horig : ∀ r ∈ H.rules, ∀ A : N, r.lhs = .orig A → StartsWithTm r.rhs) :
    lang (phase3UnfoldAux H) = lang H ∧
    AlphaClosed order order.length (phase3UnfoldAux H) ∧
    ∀ r ∈ (phase3UnfoldAux H).rules, StartsWithTm r.rhs := by
  refine ⟨lang_unfoldLeading isRuleOfAux H, alphaClosed_unfoldLeading hclosed, ?_⟩
  intro r' hr'
  rcases mem_unfoldLeading_rules_iff.mp hr' with
    ⟨r, hr, hp, hreq⟩ | ⟨r, hr, hp, ⟨hnot, hreq⟩ | ⟨X, β, r₂, hrhs, hr₂, hX, hreq⟩⟩
  · subst hreq
    have hlhs_c := hclosed r'.lhs (lhs_mem_allNTs hr)
    cases hl : r'.lhs with
    | orig A => exact horig r' hr A hl
    | aux _ => simp [isRuleOfAux, hl] at hp
    | term _ => rw [hl] at hlhs_c; exact False.elim hlhs_c
  · subst hreq
    obtain ⟨hne, _, _⟩ := haux r' hr
    cases hrhs : r'.rhs with
    | nil => exact absurd hrhs hne
    | cons s β =>
        cases s with
        | tm a => exact ⟨a, β, rfl⟩
        | nt X => exact absurd hrhs (hnot X β)
  · subst hreq
    have hX_c := hclosed X (rhs_nt_mem_allNTs hr (by rw [hrhs]; exact List.mem_cons_self ..))
    cases X with
    | orig B =>
        obtain ⟨a, γ, hγ⟩ := horig r₂ hr₂ B hX
        exact ⟨a, γ ++ β, by simp [hγ]⟩
    | aux C => exact absurd hrhs ((haux r hr).2.1 C β)
    | term _ => exact False.elim hX_c

/-- Replaces any terminal symbol in a rule tail by its wrapper nonterminal `.term b`. -/
def wrapTailSym {N T : Type} : Sym (GNFNonTerm N T) T → GNFNonTerm N T
  | Sym.nt X => X
  | Sym.tm b => .term b

/-- Collects all terminals appearing in rule tails (after position `0`) of `H`. -/
def tailTerms {N T : Type} [DecidableEq T] (H : GreibCFG (GNFNonTerm N T) T) : List T :=
  (H.rules.flatMap fun r =>
    match r.rhs with
    | _ :: tail =>
        tail.filterMap fun s =>
          match s with
          | Sym.tm b => some b
          | Sym.nt _ => none
    | [] => []).dedup

/-- Phase 3b: wraps every non-leading terminal `b` in rule tails via `.term b → [Sym.tm b]`,
converting a terminal-leading grammar into exact Greibach Normal Form. -/
def wrapNonLeadingTerminals {N T : Type} [DecidableEq N] [DecidableEq T]
    (H : GreibCFG (GNFNonTerm N T) T) : GreibCFG (GNFNonTerm N T) T where
  start := H.start
  rules :=
    let mainRules := H.rules.map fun r =>
      match r.rhs with
      | Sym.tm a :: tail => Rule.mk r.lhs (Sym.tm a :: (tail.map wrapTailSym).map Sym.nt)
      | _ => r
    let termRules := (tailTerms H).map fun b => Rule.mk (.term b) [Sym.tm b]
    (mainRules ++ termRules).dedup

/-- `wrapNonLeadingTerminals H` satisfies `IsGNF` whenever every rule of `H` starts with a terminal. -/
theorem wrapNonLeadingTerminals_isGNF {N T : Type} [DecidableEq N] [DecidableEq T]
    {H : GreibCFG (GNFNonTerm N T) T} (htm : ∀ r ∈ H.rules, StartsWithTm r.rhs) :
    IsGNF (wrapNonLeadingTerminals H) := by
  intro r' hr'
  simp only [wrapNonLeadingTerminals, List.mem_dedup, List.mem_append, List.mem_map] at hr'
  rcases hr' with ⟨r, hr, rfl⟩ | ⟨b, _, rfl⟩
  · obtain ⟨a, tail, htail⟩ := htm r hr
    rw [htail]
    exact ⟨a, tail.map wrapTailSym, rfl⟩
  · exact ⟨b, [], rfl⟩

/-- No `.term _` occurs in `H` predicate (satisfied after Phase 3a). -/
def NoTermNT {N T : Type} [DecidableEq N] [DecidableEq T]
    (H : GreibCFG (GNFNonTerm N T) T) : Prop :=
  ∀ b : T, GNFNonTerm.term b ∉ allNTs H

/-- Soundness of `wrapNonLeadingTerminals`: every derivation in the wrapped grammar lifts to `H`. -/
theorem wrapNonLeadingTerminals_sound {N T : Type} [DecidableEq N] [DecidableEq T]
    {H : GreibCFG (GNFNonTerm N T) T}
    (hnoterm : NoTermNT H) (htm : ∀ r ∈ H.rules, StartsWithTm r.rhs) :
    ∀ {k : Nat} {γ : List (Sym (GNFNonTerm N T) T)} {w : List T},
      YieldsN (wrapNonLeadingTerminals H) k γ w →
      Yields H (γ.map fun s => match s with | Sym.nt (.term b) => Sym.tm b | s => s) w := by
  intro k γ w h
  induction h with
  | nil => exact ⟨0, .nil⟩
  | cons_tm a _ ih =>
      obtain ⟨k', hk'⟩ := ih
      exact ⟨k', .cons_tm a hk'⟩
  | @cons_nt r' hr' _ _ _ w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨k₁, hk₁⟩ := ih₁
      obtain ⟨k₂, hk₂⟩ := ih₂
      simp only [wrapNonLeadingTerminals, List.mem_dedup, List.mem_append, List.mem_map] at hr'
      rcases hr' with ⟨r, hr, rfl⟩ | ⟨b, _, rfl⟩
      · obtain ⟨a, tail, htail⟩ := htm r hr
        rw [htail] at hk₁ ⊢
        have hlhs_not_term : ∀ b, r.lhs ≠ .term b := fun b heq =>
          hnoterm b (heq ▸ lhs_mem_allNTs hr)
        have hmap_lhs : (match (Sym.nt r.lhs : Sym (GNFNonTerm N T) T) with
            | Sym.nt (.term b) => Sym.tm b
            | s => s) = Sym.nt r.lhs := by
          cases hl : r.lhs with
          | orig _ => rfl
          | aux _ => rfl
          | term b => exact absurd hl (hlhs_not_term b)
        have hmap_tail : ∀ s ∈ tail,
            (match (Sym.nt (wrapTailSym s) : Sym (GNFNonTerm N T) T) with
              | Sym.nt (.term b) => Sym.tm b
              | s => s) = s := by
          intro s hs
          cases s with
          | tm b => rfl
          | nt X =>
              cases hX : X with
              | orig _ => rfl
              | aux _ => rfl
              | term b =>
                  exact absurd (rhs_nt_mem_allNTs hr (by rw [htail]; exact List.mem_cons_of_mem _ (hX ▸ hs)))
                    (hnoterm b)
        have hrhs_eq :
            (Sym.tm a :: (tail.map wrapTailSym).map Sym.nt).map
              (fun s => match s with | Sym.nt (.term b) => Sym.tm b | s => s) =
            Sym.tm a :: tail := by
          simp only [List.map_cons, List.map_map, List.cons.injEq, true_and]
          have hcongr : tail.map ((fun s => match s with | Sym.nt (.term b) => Sym.tm b | s => s) ∘
              Sym.nt ∘ wrapTailSym) = tail.map id :=
            List.map_congr_left fun s hs => hmap_tail s hs
          exact hcongr.trans (List.map_id tail)
        rw [hrhs_eq] at hk₁
        rw [List.map_cons, hmap_lhs]
        exact ⟨k₁ + k₂ + 1, .cons_nt hr (by rw [htail]; exact hk₁) hk₂⟩
      · simp only [List.map_cons, List.map_nil] at hk₁ ⊢
        obtain ⟨w₁', rfl, hnil⟩ := yieldsN_cons_tm_iff.mp hk₁
        rcases yieldsN_nil_iff.mp hnil with ⟨_, rfl⟩
        exact ⟨k₂, .cons_tm b hk₂⟩

/-- Completeness of `wrapNonLeadingTerminals`: every derivation in `H` is simulated in
`wrapNonLeadingTerminals H`. -/
theorem wrapNonLeadingTerminals_complete {N T : Type} [DecidableEq N] [DecidableEq T]
    {H : GreibCFG (GNFNonTerm N T) T} (htm : ∀ r ∈ H.rules, StartsWithTm r.rhs) :
    ∀ {k : Nat} {γ : List (Sym (GNFNonTerm N T) T)} {w : List T},
      YieldsN H k γ w → Yields (wrapNonLeadingTerminals H) γ w := by
  intro k γ w h
  induction h with
  | nil => exact ⟨0, .nil⟩
  | cons_tm a _ ih =>
      obtain ⟨k', hk'⟩ := ih
      exact ⟨k', .cons_tm a hk'⟩
  | @cons_nt r hr _ _ _ w₁ w₂ _ _ ih₁ ih₂ =>
      obtain ⟨a, tail, htail⟩ := htm r hr
      rw [htail] at ih₁
      obtain ⟨k₁, hk₁⟩ := ih₁
      obtain ⟨w₁', rfl, hk₁_tail⟩ := yieldsN_cons_tm_iff.mp hk₁
      obtain ⟨k₂, hk₂⟩ := ih₂
      -- Lift `hk₁_tail` from `tail` to `(tail.map wrapTailSym).map Sym.nt`.
      have hwrap_tail : ∀ (δ : List (Sym (GNFNonTerm N T) T)) {u : List T},
          (∀ b, Sym.tm b ∈ δ → b ∈ tailTerms H) →
          Yields (wrapNonLeadingTerminals H) δ u →
          Yields (wrapNonLeadingTerminals H) ((δ.map wrapTailSym).map Sym.nt) u := by
        intro δ
        induction δ with
        | nil =>
            intro u _ ⟨ku, hku⟩
            rcases yieldsN_nil_iff.mp hku with ⟨rfl, rfl⟩
            exact ⟨0, .nil⟩
        | cons s δ' ihδ =>
            intro u hbt ⟨ku, hku⟩
            cases s with
            | tm b =>
                obtain ⟨u', rfl, hku'⟩ := yieldsN_cons_tm_iff.mp hku
                obtain ⟨k', hk'⟩ := ihδ (fun c hc => hbt c (List.mem_cons_of_mem _ hc)) ⟨ku, hku'⟩
                have hb_mem : b ∈ tailTerms H := hbt b (List.mem_cons_self ..)
                have htrule : Rule.mk (.term b) [Sym.tm b] ∈ (wrapNonLeadingTerminals H).rules := by
                  simp only [wrapNonLeadingTerminals, List.mem_dedup, List.mem_append, List.mem_map]
                  exact Or.inr ⟨b, hb_mem, rfl⟩
                exact ⟨0 + k' + 1, .cons_nt htrule (.cons_tm b .nil) hk'⟩
            | nt X =>
                obtain ⟨rX, ka, kb, ua, ub, hrX, rfl, rfl, rfl, ha, hb⟩ :=
                  yieldsN_cons_nt_iff.mp hku
                obtain ⟨kb', hkb'⟩ := ihδ (fun c hc => hbt c (List.mem_cons_of_mem _ hc)) ⟨kb, hb⟩
                exact ⟨ka + kb' + 1, .cons_nt hrX ha hkb'⟩
      have htail_terms : ∀ b, Sym.tm b ∈ tail → b ∈ tailTerms H := by
        intro b hb
        simp only [tailTerms, List.mem_dedup, List.mem_flatMap]
        refine ⟨r, hr, ?_⟩
        rw [htail]
        exact List.mem_filterMap.mpr ⟨Sym.tm b, hb, rfl⟩
      obtain ⟨kt, hkt⟩ := hwrap_tail tail htail_terms ⟨k₁, hk₁_tail⟩
      have hmain_rule : Rule.mk r.lhs (Sym.tm a :: (tail.map wrapTailSym).map Sym.nt) ∈
          (wrapNonLeadingTerminals H).rules := by
        simp only [wrapNonLeadingTerminals, List.mem_dedup, List.mem_append, List.mem_map]
        exact Or.inl ⟨r, hr, by rw [htail]⟩
      exact ⟨kt + k₂ + 1, .cons_nt hmain_rule (.cons_tm a hkt) hk₂⟩

/-- `wrapNonLeadingTerminals H` preserves the generated language identically. -/
theorem lang_wrapNonLeadingTerminals {N T : Type} [DecidableEq N] [DecidableEq T]
    {H : GreibCFG (GNFNonTerm N T) T}
    (hnoterm : NoTermNT H) (htm : ∀ r ∈ H.rules, StartsWithTm r.rhs) :
    lang (wrapNonLeadingTerminals H) = lang H := by
  ext w
  rw [mem_lang_iff_yields, mem_lang_iff_yields]
  have hstart_not_term : ∀ b, H.start ≠ .term b := fun b heq =>
    hnoterm b (heq ▸ start_mem_allNTs H)
  have hstart_map :
      ([Sym.nt H.start].map fun s => match s with | Sym.nt (.term b) => Sym.tm b | s => s) =
      [Sym.nt H.start] := by
    cases hs : H.start with
    | orig _ => rfl
    | aux _ => rfl
    | term b => exact absurd hs (hstart_not_term b)
  constructor
  · rintro ⟨k, hk⟩
    have h := wrapNonLeadingTerminals_sound hnoterm htm hk
    simpa [wrapNonLeadingTerminals, hstart_map] using h
  · rintro ⟨k, hk⟩
    exact wrapNonLeadingTerminals_complete htm hk

/-! ## Section 4: Complete Greibach (1965) 3-Phase Transformation (`toGNF`) -/

/-- Greibach's (1965) complete ordered-nonterminal transformation to Greibach Normal Form:
1. Eliminate `ε`-productions and unit productions (`cleanCFG`),
2. Embed into `GNFNonTerm N T` along `order := allNTs (cleanCFG G)`,
3. Phase 1 forward triangularization (`phase1Loop`),
4. Phase 2 backward substitution (`phase2Loop`),
5. Phase 3a auxiliary unfolding (`phase3UnfoldAux`) and Phase 3b terminal wrapping
   (`wrapNonLeadingTerminals`). -/
def toGNF {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    GreibCFG (GNFNonTerm N T) T :=
  let G₀ := cleanCFG G
  let order := allNTs G₀
  let G₁ := mapNT (GNFNonTerm.orig (T := T)) G₀
  let G₂ := phase1Loop order order.length G₁
  let G₃ := phase2Loop order order.length G₂
  let G₄ := phase3UnfoldAux G₃
  wrapNonLeadingTerminals G₄

/-- Base-case Phase 1 invariant for the embedded cleaned grammar `mapNT .orig (cleanCFG G)`. -/
private theorem base_phase1Inv {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    let G₀ := cleanCFG G
    Phase1Inv (allNTs G₀) 0 (mapNT (GNFNonTerm.orig (T := T)) G₀) := by
  set G₀ := cleanCFG G
  obtain ⟨heps, hunit⟩ := cleanCFG_isEpsFree_and_isUnitFree G
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    simp only [allNTs, mapNT, List.mem_dedup, List.mem_cons] at hX
    rcases hX with rfl | hfm
    · exact start_mem_allNTs G₀
    · obtain ⟨r', hr', hmem⟩ := List.mem_flatMap.mp hfm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
      rcases List.mem_cons.mp hmem with rfl | hfilt
      · exact lhs_mem_allNTs hr
      · obtain ⟨s', hs', hsome⟩ := List.mem_filterMap.mp hfilt
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hs'
        cases s with
        | tm _ => simp [mapSym] at hsome
        | nt B =>
            simp only [mapSym, Option.some.injEq] at hsome
            subst hsome
            exact rhs_nt_mem_allNTs hr hs
  · intro r' hr'
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hr'
    refine ⟨?_, ?_, ?_⟩
    · intro hnil
      exact heps r hr (List.map_eq_nil_iff.mp hnil)
    · intro C β heq
      dsimp only [mapRule] at heq
      cases hrhs : r.rhs with
      | nil => exact heps r hr hrhs
      | cons s _ =>
          rw [hrhs, List.map_cons] at heq
          injection heq with hs _
          cases s <;> simp [mapSym] at hs
    · intro A B rest _ heq
      dsimp only [mapRule] at heq
      cases hrhs : r.rhs with
      | nil => exact absurd hrhs (heps r hr)
      | cons s tail =>
          rw [hrhs, List.map_cons] at heq
          injection heq with hs hrest
          cases s with
          | tm _ => simp [mapSym] at hs
          | nt B' =>
              have hBeq : B' = B := GNFNonTerm.orig_injective (Sym.nt.inj hs)
              subst hBeq hrest
              refine ⟨?_, ?_⟩
              · intro hnil
                have htail : tail = [] := List.map_eq_nil_iff.mp hnil
                exact hunit r hr B' (by rw [hrhs, htail])
              · intro C δ heq2
                cases htc : tail with
                | nil => simp [htc] at heq2
                | cons s' _ =>
                    rw [htc, List.map_cons] at heq2
                    injection heq2 with hs' _
                    cases s' <;> simp [mapSym] at hs'
  · intro _ _ _ _ hlt; omega

/-- **Greibach (1965) Structural Theorem:** `toGNF G` is always in Greibach Normal Form. -/
theorem greib65_toGNF_isGNF {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    IsGNF (toGNF G) := by
  set G₀ := cleanCFG G
  set order := allNTs G₀
  set G₁ := mapNT (GNFNonTerm.orig (T := T)) G₀
  have hinv0 : Phase1Inv order 0 G₁ := base_phase1Inv G
  have h1 := (phase1Loop_correct (nodup_allNTs G₀) G₁ hinv0 order.length (le_refl _)).2
  obtain ⟨hc2, ha2, _, ht2⟩ :=
    phase2Loop_inv (nodup_allNTs G₀) (phase1Loop order order.length G₁) h1 order.length (le_refl _)
  have ht2_all : ∀ r ∈ (phase2Loop order order.length (phase1Loop order order.length G₁)).rules,
      ∀ A : N, r.lhs = .orig A → StartsWithTm r.rhs :=
    fun r hr A hlhs => ht2 r hr A hlhs (by simp [order])
  have h3 := phase3UnfoldAux_correct hc2 ha2 ht2_all
  exact wrapNonLeadingTerminals_isGNF h3.2.2

/-- **Greibach (1965) Exact Language Theorem:** `lang (toGNF G) = lang G \ {[]}`. -/
theorem greib65_toGNF_lang_eq {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    lang (toGNF G) = lang G \ {[]} := by
  set G₀ := cleanCFG G
  set order := allNTs G₀
  set G₁ := mapNT (GNFNonTerm.orig (T := T)) G₀
  have hinv0 : Phase1Inv order 0 G₁ := base_phase1Inv G
  obtain ⟨hlang1, h1⟩ := phase1Loop_correct (nodup_allNTs G₀) G₁ hinv0 order.length (le_refl _)
  obtain ⟨hc2, ha2, _, ht2⟩ :=
    phase2Loop_inv (nodup_allNTs G₀) (phase1Loop order order.length G₁) h1 order.length (le_refl _)
  have ht2_all : ∀ r ∈ (phase2Loop order order.length (phase1Loop order order.length G₁)).rules,
      ∀ A : N, r.lhs = .orig A → StartsWithTm r.rhs :=
    fun r hr A hlhs => ht2 r hr A hlhs (by simp [order])
  obtain ⟨hlang3, hc3, htm3⟩ := phase3UnfoldAux_correct hc2 ha2 ht2_all
  have hnoterm : NoTermNT (phase3UnfoldAux
      (phase2Loop order order.length (phase1Loop order order.length G₁))) :=
    fun b hm => hc3 (.term b) hm
  change lang (wrapNonLeadingTerminals
    (phase3UnfoldAux (phase2Loop order order.length (phase1Loop order order.length G₁)))) = _
  rw [lang_wrapNonLeadingTerminals hnoterm htm3, hlang3, lang_phase2Loop, hlang1,
    lang_mapNT GNFNonTerm.orig_injective, lang_cleanCFG]

/-! ## Section 5: Chomsky Normal Form (`toCNF`) and Strict `2`-GNF (`toGNF2`) -/

/-- A rule is in Chomsky Normal Form (`IsCNFRule`) if it has the form `A → a` or `A → B C`. -/
def IsCNFRule {N T : Type} (r : Rule N T) : Prop :=
  (∃ a : T, r.rhs = [Sym.tm a]) ∨ (∃ B C : N, r.rhs = [Sym.nt B, Sym.nt C])

/-- A grammar is in Chomsky Normal Form (`IsCNF`) if every production rule satisfies `IsCNFRule`. -/
def IsCNF {N T : Type} (G : GreibCFG N T) : Prop :=
  ∀ r ∈ G.rules, IsCNFRule r

/-- Nonterminal type for terminal-wrapping prior to binarization. -/
inductive CNFWrapNT (N T : Type) where
  -- Original nonterminal from the cleaned grammar.
  | orig (A : N)
  -- Wrapper nonterminal `term b → b` for terminals inside rules of length `≥ 2`.
  | term (b : T)
  deriving DecidableEq, Repr

/-- Wraps any symbol inside a rule of length `≥ 2` into a `CNFWrapNT`. -/
def cnfWrapSym {N T : Type} : Sym N T → CNFWrapNT N T
  | Sym.nt A => .orig A
  | Sym.tm b => .term b

/-- Collects all terminals appearing in rules of length `≥ 2`. -/
def longRuleTerms {N T : Type} [DecidableEq T] (G : GreibCFG N T) : List T :=
  (G.rules.flatMap fun r =>
    if 2 ≤ r.rhs.length then
      r.rhs.filterMap fun s =>
        match s with
        | Sym.tm b => some b
        | Sym.nt _ => none
    else []).dedup

/-- Step 1 of `toCNF`: replaces terminals in rules of length `≥ 2` by wrapper nonterminals
`term b → b`. -/
def cnfWrapTerminals {N T : Type} [DecidableEq N] [DecidableEq T]
    (G : GreibCFG N T) : GreibCFG (CNFWrapNT N T) T where
  start := .orig G.start
  rules :=
    let mainRules := G.rules.map fun r =>
      if 2 ≤ r.rhs.length then
        Rule.mk (.orig r.lhs) ((r.rhs.map cnfWrapSym).map Sym.nt)
      else
        Rule.mk (.orig r.lhs) (r.rhs.map (mapSym CNFWrapNT.orig))
    let termRules := (longRuleTerms G).map fun b => Rule.mk (.term b) [Sym.tm b]
    (mainRules ++ termRules).dedup

/-- Every rule of `cnfWrapTerminals G` (for `ε`-free, unit-free `G`) is either a single terminal
`A → [Sym.tm a]` or a nonterminal string of length `≥ 2`. -/
theorem cnfWrapTerminals_shape {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : GreibCFG N T} (heps : IsEpsFree G) (hunit : IsUnitFree G) :
    ∀ r ∈ (cnfWrapTerminals G).rules,
      (∃ a : T, r.rhs = [Sym.tm a]) ∨
      (∃ α : List (CNFWrapNT N T), r.rhs = α.map Sym.nt ∧ 2 ≤ α.length) := by
  intro r' hr'
  simp only [cnfWrapTerminals, List.mem_dedup, List.mem_append, List.mem_map] at hr'
  rcases hr' with ⟨r, hr, rfl⟩ | ⟨b, _, rfl⟩
  · by_cases hlen : 2 ≤ r.rhs.length
    · simp only [hlen, ↓reduceIte]
      exact Or.inr ⟨r.rhs.map cnfWrapSym, rfl, by simpa using hlen⟩
    · simp only [hlen, ↓reduceIte]
      cases hrhs : r.rhs with
      | nil => exact absurd hrhs (heps r hr)
      | cons s rest =>
          cases rest with
          | nil =>
              cases s with
              | tm a => exact Or.inl ⟨a, rfl⟩
              | nt B => exact absurd hrhs (hunit r hr B)
          | cons _ _ =>
              rw [hrhs] at hlen
              simp at hlen
  · exact Or.inl ⟨b, rfl⟩

/-- Language preservation for `cnfWrapTerminals`. -/
theorem lang_cnfWrapTerminals {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    lang (cnfWrapTerminals G) = lang G := by
  have hsound : ∀ {k : Nat} {γ : List (Sym (CNFWrapNT N T) T)} {w : List T},
      YieldsN (cnfWrapTerminals G) k γ w →
      Yields G (γ.map fun s => match s with
        | Sym.tm a => Sym.tm a
        | Sym.nt (.orig A) => Sym.nt A
        | Sym.nt (.term b) => Sym.tm b) w := by
    intro k γ w h
    induction h with
    | nil => exact ⟨0, .nil⟩
    | cons_tm a _ ih =>
        obtain ⟨k', hk'⟩ := ih
        exact ⟨k', .cons_tm a hk'⟩
    | @cons_nt r' hr' _ _ _ w₁ w₂ _ _ ih₁ ih₂ =>
        obtain ⟨k₁, hk₁⟩ := ih₁
        obtain ⟨k₂, hk₂⟩ := ih₂
        simp only [cnfWrapTerminals, List.mem_dedup, List.mem_append, List.mem_map] at hr'
        rcases hr' with ⟨r, hr, rfl⟩ | ⟨b, _, rfl⟩
        · by_cases hlen : 2 ≤ r.rhs.length
          · simp only [hlen, ↓reduceIte] at hk₁ ⊢
            have hrhs_eq :
                ((r.rhs.map cnfWrapSym).map Sym.nt).map (fun s => match s with
                  | Sym.tm a => Sym.tm a
                  | Sym.nt (.orig A) => Sym.nt A
                  | Sym.nt (.term b) => Sym.tm b) = r.rhs := by
              rw [List.map_map, List.map_map]
              exact List.map_id'' (fun s => by cases s <;> rfl) r.rhs
            rw [hrhs_eq] at hk₁
            exact ⟨k₁ + k₂ + 1, .cons_nt hr hk₁ hk₂⟩
          · simp only [hlen, ↓reduceIte] at hk₁ ⊢
            have hrhs_eq :
                (r.rhs.map (mapSym CNFWrapNT.orig)).map (fun s => match s with
                  | Sym.tm a => Sym.tm a
                  | Sym.nt (.orig A) => Sym.nt A
                  | Sym.nt (.term b) => Sym.tm b) = r.rhs := by
              rw [List.map_map]
              exact List.map_id'' (fun s => by cases s <;> rfl) r.rhs
            rw [hrhs_eq] at hk₁
            exact ⟨k₁ + k₂ + 1, .cons_nt hr hk₁ hk₂⟩
        · simp only [List.map_cons, List.map_nil] at hk₁ ⊢
          obtain ⟨w₁', rfl, hnil⟩ := yieldsN_cons_tm_iff.mp hk₁
          rcases yieldsN_nil_iff.mp hnil with ⟨_, rfl⟩
          exact ⟨k₂, .cons_tm b hk₂⟩
  have hcomplete : ∀ {k : Nat} {γ : List (Sym N T)} {w : List T},
      YieldsN G k γ w → Yields (cnfWrapTerminals G) (γ.map (mapSym CNFWrapNT.orig)) w := by
    intro k γ w h
    induction h with
    | nil => exact ⟨0, .nil⟩
    | cons_tm a _ ih =>
        obtain ⟨k', hk'⟩ := ih
        exact ⟨k', .cons_tm a hk'⟩
    | @cons_nt r hr _ _ _ w₁ w₂ _ _ ih₁ ih₂ =>
        obtain ⟨k₁, hk₁⟩ := ih₁
        obtain ⟨k₂, hk₂⟩ := ih₂
        by_cases hlen : 2 ≤ r.rhs.length
        · have hlift : ∀ (δ : List (Sym N T)) {u : List T},
              (∀ b, Sym.tm b ∈ δ → b ∈ longRuleTerms G) →
              Yields (cnfWrapTerminals G) (δ.map (mapSym CNFWrapNT.orig)) u →
              Yields (cnfWrapTerminals G) ((δ.map cnfWrapSym).map Sym.nt) u := by
            intro δ
            induction δ with
            | nil =>
                intro u _ ⟨ku, hku⟩
                rcases yieldsN_nil_iff.mp hku with ⟨rfl, rfl⟩
                exact ⟨0, .nil⟩
            | cons s δ' ihδ =>
                intro u hbt ⟨ku, hku⟩
                cases s with
                | tm b =>
                    obtain ⟨u', rfl, hku'⟩ := yieldsN_cons_tm_iff.mp hku
                    obtain ⟨k', hk'⟩ := ihδ (fun c hc => hbt c (List.mem_cons_of_mem _ hc)) ⟨ku, hku'⟩
                    have htrule : Rule.mk (.term b) [Sym.tm b] ∈ (cnfWrapTerminals G).rules := by
                      simp only [cnfWrapTerminals, List.mem_dedup, List.mem_append, List.mem_map]
                      exact Or.inr ⟨b, hbt b (List.mem_cons_self ..), rfl⟩
                    exact ⟨0 + k' + 1, .cons_nt htrule (.cons_tm b .nil) hk'⟩
                | nt A =>
                    obtain ⟨rA, ka, kb, ua, ub, hrA, hlhsA, rfl, rfl, ha, hb⟩ :=
                      yieldsN_cons_nt_iff.mp hku
                    obtain ⟨kb', hkb'⟩ := ihδ (fun c hc => hbt c (List.mem_cons_of_mem _ hc)) ⟨kb, hb⟩
                    simp only [List.map_cons, cnfWrapSym]
                    rw [← hlhsA]
                    exact ⟨ka + kb' + 1, .cons_nt hrA ha hkb'⟩
          have hbt : ∀ b, Sym.tm b ∈ r.rhs → b ∈ longRuleTerms G := by
            intro b hb
            simp only [longRuleTerms, List.mem_dedup, List.mem_flatMap]
            refine ⟨r, hr, ?_⟩
            simp only [hlen, ↓reduceIte]
            exact List.mem_filterMap.mpr ⟨Sym.tm b, hb, rfl⟩
          obtain ⟨k₁', hk₁'⟩ := hlift r.rhs hbt ⟨k₁, hk₁⟩
          have hrule : Rule.mk (.orig r.lhs) ((r.rhs.map cnfWrapSym).map Sym.nt) ∈
              (cnfWrapTerminals G).rules := by
            simp only [cnfWrapTerminals, List.mem_dedup, List.mem_append, List.mem_map]
            exact Or.inl ⟨r, hr, by simp [hlen]⟩
          exact ⟨k₁' + k₂ + 1, .cons_nt hrule hk₁' hk₂⟩
        · have hrule : Rule.mk (.orig r.lhs) (r.rhs.map (mapSym CNFWrapNT.orig)) ∈
              (cnfWrapTerminals G).rules := by
            simp only [cnfWrapTerminals, List.mem_dedup, List.mem_append, List.mem_map]
            exact Or.inl ⟨r, hr, by simp [hlen]⟩
          exact ⟨k₁ + k₂ + 1, .cons_nt hrule hk₁ hk₂⟩
  ext w
  rw [mem_lang_iff_yields, mem_lang_iff_yields]
  constructor
  · rintro ⟨k, hk⟩; simpa [cnfWrapTerminals] using hsound hk
  · rintro ⟨k, hk⟩; simpa [cnfWrapTerminals, mapSym] using hcomplete hk

/-- Nonterminal type for binarizing long nonterminal chains `A → B₁ B₂ … B_k` (`k ≥ 2`). -/
inductive BinNT (M : Type) where
  -- Atomic nonterminal from the wrapped grammar.
  | atom (X : M)
  -- Auxiliary nonterminal representing a nonterminal suffix of length `≥ 2`.
  | chain (xs : List M)
  deriving DecidableEq, Repr

/-- Binarizes a nonterminal list `xs` of length `≥ 2` from left-hand side `lhs`. -/
def binarizeChain {M T : Type} (lhs : BinNT M) : List M → List (Rule (BinNT M) T)
  | [X, Y] => [Rule.mk lhs [Sym.nt (.atom X), Sym.nt (.atom Y)]]
  | X :: Y :: Z :: rest =>
      Rule.mk lhs [Sym.nt (.atom X), Sym.nt (.chain (Y :: Z :: rest))] ::
        binarizeChain (.chain (Y :: Z :: rest)) (Y :: Z :: rest)
  | _ => []

/-- Every rule emitted by `binarizeChain` is a binary CNF rule `A → B C`. -/
theorem binarizeChain_isCNF {M T : Type} :
    ∀ (lhs : BinNT M) (xs : List M),
      ∀ r ∈ binarizeChain (T := T) lhs xs, IsCNFRule r
  | _, [], _, hr => by cases hr
  | _, [_], _, hr => by cases hr
  | lhs, [X, Y], r, hr => by
      simp only [binarizeChain, List.mem_singleton] at hr
      subst hr
      exact Or.inr ⟨.atom X, .atom Y, rfl⟩
  | lhs, X :: Y :: Z :: rest, r, hr => by
      simp only [binarizeChain, List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact Or.inr ⟨.atom X, .chain (Y :: Z :: rest), rfl⟩
      · exact binarizeChain_isCNF (.chain (Y :: Z :: rest)) (Y :: Z :: rest) r hr'

/-- Binarizes every rule of a wrapped grammar `H` into Chomsky Normal Form. -/
def binarizeCFG {M T : Type} [DecidableEq M] [DecidableEq T]
    (H : GreibCFG M T) : GreibCFG (BinNT M) T where
  start := .atom H.start
  rules := (H.rules.flatMap fun r =>
    match r.rhs with
    | [Sym.tm a] => [Rule.mk (.atom r.lhs) [Sym.tm a]]
    | _ =>
        match extractNTs r.rhs with
        | some α => binarizeChain (.atom r.lhs) α
        | none => []).dedup

/-- `binarizeCFG H` is in strict Chomsky Normal Form (`IsCNF`). -/
theorem binarizeCFG_isCNF {M T : Type} [DecidableEq M] [DecidableEq T] (H : GreibCFG M T) :
    IsCNF (binarizeCFG H) := by
  intro r' hr'
  simp only [binarizeCFG, List.mem_dedup, List.mem_flatMap] at hr'
  obtain ⟨r, _, hmem⟩ := hr'
  cases hrhs : r.rhs with
  | nil =>
      rw [hrhs] at hmem
      simp [extractNTs, binarizeChain] at hmem
  | cons s rest =>
      cases s with
      | tm a =>
          cases rest with
          | nil =>
              rw [hrhs] at hmem
              simp only [List.mem_singleton] at hmem
              subst hmem
              exact Or.inl ⟨a, rfl⟩
          | cons _ _ =>
              rw [hrhs] at hmem
              simp [extractNTs] at hmem
      | nt X =>
          rw [hrhs] at hmem
          dsimp only at hmem
          cases hext : extractNTs (Sym.nt X :: rest) with
          | none => rw [hext] at hmem; cases hmem
          | some α =>
              rw [hext] at hmem
              exact binarizeChain_isCNF (.atom r.lhs) α r' hmem

/-- `binarizeChain` only emits rules whose LHS is `lhs` or `.chain ys` for some suffix `ys`,
and every `.chain` rule splits `X :: Y :: rest` into `[atom X, atom Y]` or `[atom X, chain (Y :: rest)]`. -/
theorem binarizeChain_rule_shape {M T : Type} :
    ∀ (lhs : BinNT M) (xs : List M) (r : Rule (BinNT M) T),
      r ∈ binarizeChain lhs xs →
      (r.lhs = lhs ∧
        ((∃ X Y, xs = [X, Y] ∧ r.rhs = [Sym.nt (.atom X), Sym.nt (.atom Y)]) ∨
         (∃ X Y Z rest, xs = X :: Y :: Z :: rest ∧
           r.rhs = [Sym.nt (.atom X), Sym.nt (.chain (Y :: Z :: rest))]))) ∨
      (∃ X Y, r = Rule.mk (.chain [X, Y]) [Sym.nt (.atom X), Sym.nt (.atom Y)]) ∨
      (∃ X Y Z rest,
        r = Rule.mk (.chain (X :: Y :: Z :: rest))
          [Sym.nt (.atom X), Sym.nt (.chain (Y :: Z :: rest))])
  | _, [], _, hr => by cases hr
  | _, [_], _, hr => by cases hr
  | lhs, [X, Y], r, hr => by
      simp only [binarizeChain, List.mem_singleton] at hr
      subst hr
      exact Or.inl ⟨rfl, Or.inl ⟨X, Y, rfl, rfl⟩⟩
  | lhs, X :: Y :: Z :: rest, r, hr => by
      simp only [binarizeChain, List.mem_cons] at hr
      rcases hr with rfl | hr'
      · exact Or.inl ⟨rfl, Or.inr ⟨X, Y, Z, rest, rfl, rfl⟩⟩
      · rcases binarizeChain_rule_shape (.chain (Y :: Z :: rest)) (Y :: Z :: rest) r hr' with
          ⟨hlhs, ⟨A, B, hxs, hrhs⟩ | ⟨A, B, C, rest', hxs, hrhs⟩⟩ | h2 | h3
        · right; left
          refine ⟨A, B, ?_⟩
          cases r; dsimp only at hlhs hrhs; rw [hlhs, hrhs, hxs]
        · right; right
          refine ⟨A, B, C, rest', ?_⟩
          cases r; dsimp only at hlhs hrhs; rw [hlhs, hrhs, hxs]
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)

/-- Helper: simulating a chain `α` of length `≥ 2` through `binarizeChain`. -/
theorem binarizeChain_yields {M T : Type} {H' : GreibCFG (BinNT M) T} :
    ∀ (lhs : BinNT M) (α : List M) {w : List T},
      (∀ r ∈ binarizeChain lhs α, r ∈ H'.rules) →
      2 ≤ α.length →
      Yields H' ((α.map BinNT.atom).map Sym.nt) w →
      Yields H' [Sym.nt lhs] w
  | _, [], _, _, hlen, _ => by simp at hlen
  | _, [_], _, _, hlen, _ => by simp at hlen
  | lhs, [X, Y], w, hsub, _, ⟨k, hk⟩ => by
      have hr : Rule.mk lhs [Sym.nt (.atom X), Sym.nt (.atom Y)] ∈ H'.rules :=
        hsub _ (List.mem_singleton.mpr rfl)
      exact ⟨k + 1, yieldsN_single_nt_iff.mpr ⟨_, k, hr, rfl, rfl, hk⟩⟩
  | lhs, X :: Y :: Z :: rest, w, hsub, _, ⟨k, hk⟩ => by
      have hhead : Rule.mk lhs [Sym.nt (.atom X), Sym.nt (.chain (Y :: Z :: rest))] ∈ H'.rules :=
        hsub _ (List.mem_cons_self ..)
      have hsub' : ∀ r ∈ binarizeChain (.chain (Y :: Z :: rest)) (Y :: Z :: rest), r ∈ H'.rules :=
        fun r hr => hsub r (List.mem_cons_of_mem _ hr)
      obtain ⟨k₁, k₂, w₁, w₂, _, rfl, h₁, h₂⟩ :=
        (yieldsN_append_iff (α := [Sym.nt (.atom X)])
          (β := ((Y :: Z :: rest).map BinNT.atom).map Sym.nt)).mp (by simpa using hk)
      obtain ⟨kc, hkc⟩ := binarizeChain_yields (.chain (Y :: Z :: rest)) (Y :: Z :: rest)
        hsub' (by simp) ⟨k₂, h₂⟩
      exact ⟨(k₁ + kc) + 1, yieldsN_single_nt_iff.mpr
        ⟨_, k₁ + kc, hhead, rfl, rfl, h₁.append hkc⟩⟩

/-- Language preservation for `binarizeCFG` on wrapped grammars. -/
theorem lang_binarizeCFG {M T : Type} [DecidableEq M] [DecidableEq T]
    {H : GreibCFG M T}
    (hshape : ∀ r ∈ H.rules,
      (∃ a : T, r.rhs = [Sym.tm a]) ∨ (∃ α : List M, r.rhs = α.map Sym.nt ∧ 2 ≤ α.length)) :
    lang (binarizeCFG H) = lang H := by
  let expandSym : Sym (BinNT M) T → List (Sym M T) := fun s =>
    match s with
    | Sym.tm a => [Sym.tm a]
    | Sym.nt (.atom X) => [Sym.nt X]
    | Sym.nt (.chain xs) => xs.map Sym.nt
  have hsound : ∀ {k : Nat} {γ : List (Sym (BinNT M) T)} {w : List T},
      YieldsN (binarizeCFG H) k γ w → Yields H (γ.flatMap expandSym) w := by
    intro k γ w h
    induction h with
    | nil => exact ⟨0, .nil⟩
    | cons_tm a _ ih =>
        obtain ⟨k', hk'⟩ := ih
        exact ⟨k', .cons_tm a hk'⟩
    | @cons_nt r' hr' _ _ _ w₁ w₂ _ _ ih₁ ih₂ =>
        obtain ⟨k₁, hk₁⟩ := ih₁
        obtain ⟨k₂, hk₂⟩ := ih₂
        simp only [binarizeCFG, List.mem_dedup, List.mem_flatMap] at hr'
        obtain ⟨r, hr, hmem⟩ := hr'
        rcases hshape r hr with ⟨a, ha⟩ | ⟨α, hα, hαlen⟩
        · rw [ha] at hmem
          simp only [List.mem_singleton] at hmem
          subst hmem
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, expandSym] at hk₁ ⊢
          rw [← ha] at hk₁
          exact ⟨k₁ + k₂ + 1, .cons_nt hr hk₁ hk₂⟩
        · have hnot_tm : (match r.rhs with
              | [Sym.tm a] => [Rule.mk (.atom r.lhs) [Sym.tm a]]
              | _ => match extractNTs r.rhs with
                | some β => binarizeChain (.atom r.lhs) β
                | none => []) = binarizeChain (.atom r.lhs) α := by
            rw [hα]
            cases α with
            | nil => simp at hαlen
            | cons X rest =>
                change (match extractNTs ((X :: rest).map Sym.nt) with
                  | some β => binarizeChain (.atom r.lhs) β
                  | none => []) = binarizeChain (.atom r.lhs) (X :: rest)
                rw [extractNTs_map_nt]
          rw [hnot_tm] at hmem
          rcases binarizeChain_rule_shape (.atom r.lhs) α r' hmem with
            ⟨hlhs, ⟨X, Y, hαeq, hrhs⟩ | ⟨X, Y, Z, rest, hαeq, hrhs⟩⟩ |
            ⟨X, Y, rfl⟩ | ⟨X, Y, Z, rest, rfl⟩
          · rw [hrhs] at hk₁
            rw [hlhs]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, expandSym,
              List.singleton_append] at hk₁ ⊢
            have hreq : r.rhs = [Sym.nt X, Sym.nt Y] := by rw [hα, hαeq]; rfl
            rw [← hreq] at hk₁
            exact ⟨k₁ + k₂ + 1, .cons_nt hr hk₁ hk₂⟩
          · rw [hrhs] at hk₁
            rw [hlhs]
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, expandSym,
              List.singleton_append] at hk₁ ⊢
            have hreq : r.rhs = Sym.nt X :: (Y :: Z :: rest).map Sym.nt := by
              rw [hα, hαeq]; rfl
            rw [← hreq] at hk₁
            exact ⟨k₁ + k₂ + 1, .cons_nt hr hk₁ hk₂⟩
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, expandSym] at hk₁ ⊢
            exact ⟨k₁ + k₂, by simpa using hk₁.append hk₂⟩
          · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, expandSym] at hk₁ ⊢
            exact ⟨k₁ + k₂, by simpa using hk₁.append hk₂⟩
  have hcomplete : ∀ {k : Nat} {γ : List (Sym M T)} {w : List T},
      YieldsN H k γ w → Yields (binarizeCFG H) (γ.map (mapSym BinNT.atom)) w := by
    intro k γ w h
    induction h with
    | nil => exact ⟨0, .nil⟩
    | cons_tm a _ ih =>
        obtain ⟨k', hk'⟩ := ih
        exact ⟨k', .cons_tm a hk'⟩
    | @cons_nt r hr _ _ _ w₁ w₂ _ _ ih₁ ih₂ =>
        obtain ⟨k₂, hk₂⟩ := ih₂
        rcases hshape r hr with ⟨a, ha⟩ | ⟨α, hα, hαlen⟩
        · obtain ⟨k₁, hk₁⟩ := ih₁
          have hrule : Rule.mk (.atom r.lhs) [Sym.tm a] ∈ (binarizeCFG H).rules := by
            simp only [binarizeCFG, List.mem_dedup, List.mem_flatMap]
            exact ⟨r, hr, by rw [ha]; simp⟩
          rw [ha] at hk₁
          exact ⟨k₁ + k₂ + 1, .cons_nt hrule hk₁ hk₂⟩
        · have hsub : ∀ r' ∈ binarizeChain (.atom r.lhs) α, r' ∈ (binarizeCFG H).rules := by
            intro r' hr'
            simp only [binarizeCFG, List.mem_dedup, List.mem_flatMap]
            refine ⟨r, hr, ?_⟩
            rw [hα]
            cases α with
            | nil => simp at hαlen
            | cons X rest =>
                change r' ∈ match extractNTs ((X :: rest).map Sym.nt) with
                  | some β => binarizeChain (.atom r.lhs) β
                  | none => []
                rw [extractNTs_map_nt]
                exact hr'
          have hmap_eq : r.rhs.map (mapSym BinNT.atom) = (α.map BinNT.atom).map Sym.nt := by
            rw [hα, List.map_map, List.map_map]
            rfl
          rw [hmap_eq] at ih₁
          obtain ⟨k₁, hk₁⟩ := binarizeChain_yields (.atom r.lhs) α hsub hαlen ih₁
          exact ⟨k₁ + k₂, by simpa [mapSym] using hk₁.append hk₂⟩
  ext w
  rw [mem_lang_iff_yields, mem_lang_iff_yields]
  constructor
  · rintro ⟨k, hk⟩; simpa [binarizeCFG, expandSym] using hsound hk
  · rintro ⟨k, hk⟩; simpa [binarizeCFG, mapSym] using hcomplete hk

/-- Constructive conversion of any CFG into Chomsky Normal Form (`IsCNF`). -/
def toCNF {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    GreibCFG (BinNT (CNFWrapNT N T)) T :=
  binarizeCFG (cnfWrapTerminals (cleanCFG G))

/-- `toCNF G` is always in Chomsky Normal Form (`IsCNF`). -/
theorem toCNF_isCNF {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    IsCNF (toCNF G) :=
  binarizeCFG_isCNF _

/-- `toCNF G` generates `lang G \ {[]}` exactly. -/
theorem lang_toCNF {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    lang (toCNF G) = lang G \ {[]} := by
  obtain ⟨heps, hunit⟩ := cleanCFG_isEpsFree_and_isUnitFree G
  rw [toCNF, lang_binarizeCFG (cnfWrapTerminals_shape heps hunit),
    lang_cnfWrapTerminals, lang_cleanCFG]

/-! ### Left-Corner Transformation from CNF to Strict `2`-GNF (`|α| ≤ 2`) -/

/-- Nonterminals of the left-corner grammar: `base A` corresponds to original CNF nonterminal `A`,
and `lc A B` derives the suffix `v` completing `A` once left-corner `B` has been recognized. -/
inductive LC2NT (M : Type) where
  -- Original CNF nonterminal `A`.
  | base (A : M)
  -- Left-corner continuation nonterminal `H(A, B)` ("what follows `B` to complete `A`").
  | lc (A B : M)
  deriving DecidableEq, Repr

/-- Intermediate left-corner grammar `leftCornerCFG G` built from a CNF grammar `G`:
- For `B → a`: `base B → a` and `base A → a (lc A B)` (for all `A ∈ allNTs G`),
- For `D → B C`: `lc D B → base C` and `lc A B → base C (lc A D)` (for all `A ∈ allNTs G`). -/
def leftCornerCFG {M T : Type} [DecidableEq M] [DecidableEq T]
    (G : GreibCFG M T) : GreibCFG (LC2NT M) T where
  start := .base G.start
  rules :=
    let nts := allNTs G
    let termRules := G.rules.flatMap fun r =>
      match r.rhs with
      | [Sym.tm a] =>
          Rule.mk (.base r.lhs) [Sym.tm a] ::
            nts.map fun A => Rule.mk (.base A) [Sym.tm a, Sym.nt (.lc A r.lhs)]
      | _ => []
    let binRules := G.rules.flatMap fun r =>
      match r.rhs with
      | [Sym.nt B, Sym.nt C] =>
          Rule.mk (.lc r.lhs B) [Sym.nt (.base C)] ::
            nts.map fun A => Rule.mk (.lc A B) [Sym.nt (.base C), Sym.nt (.lc A r.lhs)]
      | _ => []
    (termRules ++ binRules).dedup

/-- Exact membership characterization for rules of `leftCornerCFG G`. -/
theorem mem_leftCornerCFG_rules_iff {M T : Type} [DecidableEq M] [DecidableEq T]
    {G : GreibCFG M T} {r' : Rule (LC2NT M) T} :
    r' ∈ (leftCornerCFG G).rules ↔
      (∃ B a, Rule.mk B [Sym.tm a] ∈ G.rules ∧
        (r' = Rule.mk (.base B) [Sym.tm a] ∨
         ∃ A ∈ allNTs G, r' = Rule.mk (.base A) [Sym.tm a, Sym.nt (.lc A B)])) ∨
      (∃ D B C, Rule.mk D [Sym.nt B, Sym.nt C] ∈ G.rules ∧
        (r' = Rule.mk (.lc D B) [Sym.nt (.base C)] ∨
         ∃ A ∈ allNTs G, r' = Rule.mk (.lc A B) [Sym.nt (.base C), Sym.nt (.lc A D)])) := by
  simp only [leftCornerCFG, List.mem_dedup, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (⟨r, hr, hmem⟩ | ⟨r, hr, hmem⟩)
    · cases r with
      | mk lhs rhs =>
          cases rhs with
          | nil => simp at hmem
          | cons s rest =>
              cases s with
              | nt _ => simp at hmem
              | tm a =>
                  cases rest with
                  | nil =>
                      simp only [List.mem_cons, List.mem_map] at hmem
                      rcases hmem with rfl | ⟨A, hA, rfl⟩
                      · exact Or.inl ⟨lhs, a, hr, Or.inl rfl⟩
                      · exact Or.inl ⟨lhs, a, hr, Or.inr ⟨A, hA, rfl⟩⟩
                  | cons _ _ => simp at hmem
    · cases r with
      | mk lhs rhs =>
          cases rhs with
          | nil => simp at hmem
          | cons s₁ rest₁ =>
              cases s₁ with
              | tm _ => simp at hmem
              | nt B =>
                  cases rest₁ with
                  | nil => simp at hmem
                  | cons s₂ rest₂ =>
                      cases s₂ with
                      | tm _ => simp at hmem
                      | nt C =>
                          cases rest₂ with
                          | nil =>
                              simp only [List.mem_cons, List.mem_map] at hmem
                              rcases hmem with rfl | ⟨A, hA, rfl⟩
                              · exact Or.inr ⟨lhs, B, C, hr, Or.inl rfl⟩
                              · exact Or.inr ⟨lhs, B, C, hr, Or.inr ⟨A, hA, rfl⟩⟩
                          | cons _ _ => simp at hmem
  · rintro (⟨B, a, hr, rfl | ⟨A, hA, rfl⟩⟩ | ⟨D, B, C, hr, rfl | ⟨A, hA, rfl⟩⟩)
    · exact Or.inl ⟨Rule.mk B [Sym.tm a], hr, List.mem_cons_self ..⟩
    · exact Or.inl ⟨Rule.mk B [Sym.tm a], hr,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨A, hA, rfl⟩)⟩
    · exact Or.inr ⟨Rule.mk D [Sym.nt B, Sym.nt C], hr, List.mem_cons_self ..⟩
    · exact Or.inr ⟨Rule.mk D [Sym.nt B, Sym.nt C], hr,
        List.mem_cons_of_mem _ (List.mem_map.mpr ⟨A, hA, rfl⟩)⟩

/-- Semantic interpretation of a single `LC2NT` symbol back into `G`. -/
private def LCInterpSym {M T : Type} (G : GreibCFG M T) : Sym (LC2NT M) T → List T → Prop
  | Sym.tm a, w => w = [a]
  | Sym.nt (.base A), w => Yields G [Sym.nt A] w
  | Sym.nt (.lc A B), w => ∀ u, Yields G [Sym.nt B] u → Yields G [Sym.nt A] (u ++ w)

/-- Semantic interpretation of a `LC2NT` sentential form back into `G`. -/
private inductive LCInterpList {M T : Type} (G : GreibCFG M T) :
    List (Sym (LC2NT M) T) → List T → Prop where
  | nil : LCInterpList G [] []
  | cons {s : Sym (LC2NT M) T} {γ : List (Sym (LC2NT M) T)} {w₁ w₂ : List T} :
      LCInterpSym G s w₁ → LCInterpList G γ w₂ → LCInterpList G (s :: γ) (w₁ ++ w₂)

/-- Soundness of `leftCornerCFG`: every derivation in `leftCornerCFG G` respects `LCInterpList`. -/
private theorem leftCornerCFG_sound {M T : Type} [DecidableEq M] [DecidableEq T]
    {G : GreibCFG M T} {k : Nat} {γ : List (Sym (LC2NT M) T)} {w : List T}
    (h : YieldsN (leftCornerCFG G) k γ w) : LCInterpList G γ w := by
  induction h with
  | nil => exact .nil
  | cons_tm a _ ih => exact .cons (s := Sym.tm a) rfl ih
  | @cons_nt r' hr' _ _ _ w₁ w₂ _ _ ih₁ ih₂ =>
      refine .cons ?_ ih₂
      rcases mem_leftCornerCFG_rules_iff.mp hr' with
        ⟨B, a, hr, rfl | ⟨A, _, rfl⟩⟩ | ⟨D, B, C, hr, rfl | ⟨A, _, rfl⟩⟩
      · cases ih₁ with
        | cons hs hnil =>
            cases hnil
            simp only [LCInterpSym] at hs ⊢
            subst hs
            exact ⟨1, yieldsN_single_nt_iff.mpr ⟨_, 0, hr, rfl, rfl, .cons_tm a .nil⟩⟩
      · cases ih₁ with
        | cons hs hrest =>
            cases hrest with
            | cons hlc hnil =>
                cases hnil
                simp only [LCInterpSym] at hs hlc ⊢
                subst hs
                have hBa : Yields G [Sym.nt B] [a] :=
                  ⟨1, yieldsN_single_nt_iff.mpr ⟨_, 0, hr, rfl, rfl, .cons_tm a .nil⟩⟩
                simpa using hlc [a] hBa
      · cases ih₁ with
        | cons hC hnil =>
            cases hnil
            simp only [LCInterpSym] at hC ⊢
            intro u ⟨ku, hku⟩
            obtain ⟨kc, hkc⟩ := hC
            exact ⟨(ku + kc) + 1, yieldsN_single_nt_iff.mpr ⟨_, ku + kc, hr, rfl, rfl,
              by simpa using hku.append hkc⟩⟩
      · cases ih₁ with
        | cons hC hrest =>
            cases hrest with
            | cons hlc hnil =>
                cases hnil
                simp only [LCInterpSym] at hC hlc ⊢
                intro u ⟨ku, hku⟩
                obtain ⟨kc, hkc⟩ := hC
                have hD : Yields G [Sym.nt D] (u ++ _) :=
                  ⟨(ku + kc) + 1, yieldsN_single_nt_iff.mpr ⟨_, ku + kc, hr, rfl, rfl,
                    by simpa using hku.append hkc⟩⟩
                simpa [List.append_assoc] using hlc _ hD

/-- Completeness of `leftCornerCFG`: every derivation in a CNF grammar `G` from `A` with any
top-level continuation `lc R A` yields `base R`. -/
private theorem leftCornerCFG_complete {M T : Type} [DecidableEq M] [DecidableEq T]
    {G : GreibCFG M T} (hcnf : IsCNF G) :
    ∀ (k : Nat) {A : M} {w : List T},
      YieldsN G k [Sym.nt A] w →
      ∀ (R : M) (v : List T), R ∈ allNTs G →
        ((R = A ∧ v = []) ∨ Yields (leftCornerCFG G) [Sym.nt (.lc R A)] v) →
        Yields (leftCornerCFG G) [Sym.nt (.base R)] (w ++ v) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
      intro A w hA R v hR hcont
      obtain ⟨r, k', hr, hlhs, rfl, hk'⟩ := yieldsN_single_nt_iff.mp hA
      rcases hcnf r hr with ⟨a, ha⟩ | ⟨B, C, hBC⟩
      · rw [ha] at hk'
        obtain ⟨w', rfl, hnil⟩ := yieldsN_cons_tm_iff.mp hk'
        rcases yieldsN_nil_iff.mp hnil with ⟨_, rfl⟩
        have hr_a : Rule.mk A [Sym.tm a] ∈ G.rules := by
          cases r; dsimp only at hlhs ha; subst hlhs ha; exact hr
        rcases hcont with ⟨hRA, rfl⟩ | ⟨kv, hkv⟩
        · subst hRA
          have hrule : Rule.mk (.base R) [Sym.tm a] ∈ (leftCornerCFG G).rules :=
            mem_leftCornerCFG_rules_iff.mpr (Or.inl ⟨R, a, hr_a, Or.inl rfl⟩)
          exact ⟨1, yieldsN_single_nt_iff.mpr ⟨_, 0, hrule, rfl, rfl, .cons_tm a .nil⟩⟩
        · have hrule : Rule.mk (.base R) [Sym.tm a, Sym.nt (.lc R A)] ∈ (leftCornerCFG G).rules :=
            mem_leftCornerCFG_rules_iff.mpr (Or.inl ⟨A, a, hr_a, Or.inr ⟨R, hR, rfl⟩⟩)
          exact ⟨kv + 1, yieldsN_single_nt_iff.mpr ⟨_, kv, hrule, rfl, rfl, .cons_tm a hkv⟩⟩
      · rw [hBC] at hk'
        obtain ⟨k₁, k₂, w₁, w₂, rfl, rfl, h₁, h₂⟩ :=
          (yieldsN_append_iff (α := [Sym.nt B]) (β := [Sym.nt C])).mp hk'
        have hr_bc : Rule.mk A [Sym.nt B, Sym.nt C] ∈ G.rules := by
          cases r; dsimp only at hlhs hBC; subst hlhs hBC; exact hr
        have hC_mem : C ∈ allNTs G :=
          rhs_nt_mem_allNTs hr_bc (List.mem_cons_of_mem _ (List.mem_cons_self ..))
        obtain ⟨kC, hkC⟩ := ih k₂ (by omega) h₂ C [] hC_mem (Or.inl ⟨rfl, rfl⟩)
        rw [List.append_nil] at hkC
        have hlcRB : Yields (leftCornerCFG G) [Sym.nt (.lc R B)] (w₂ ++ v) := by
          rcases hcont with ⟨hRA, rfl⟩ | ⟨kv, hkv⟩
          · subst hRA
            have hrule : Rule.mk (.lc R B) [Sym.nt (.base C)] ∈ (leftCornerCFG G).rules :=
              mem_leftCornerCFG_rules_iff.mpr (Or.inr ⟨R, B, C, hr_bc, Or.inl rfl⟩)
            exact ⟨kC + 1, yieldsN_single_nt_iff.mpr ⟨_, kC, hrule, rfl, rfl, by simpa using hkC⟩⟩
          · have hrule : Rule.mk (.lc R B) [Sym.nt (.base C), Sym.nt (.lc R A)] ∈
                (leftCornerCFG G).rules :=
              mem_leftCornerCFG_rules_iff.mpr (Or.inr ⟨A, B, C, hr_bc, Or.inr ⟨R, hR, rfl⟩⟩)
            exact ⟨(kC + kv) + 1, yieldsN_single_nt_iff.mpr
              ⟨_, kC + kv, hrule, rfl, rfl, by simpa using hkC.append hkv⟩⟩
        simpa [List.append_assoc] using ih k₁ (by omega) h₁ R (w₂ ++ v) hR (Or.inr hlcRB)

/-- `leftCornerCFG G` generates `lang G` identically for any CNF grammar `G`. -/
theorem lang_leftCornerCFG {M T : Type} [DecidableEq M] [DecidableEq T]
    {G : GreibCFG M T} (hcnf : IsCNF G) :
    lang (leftCornerCFG G) = lang G := by
  ext w
  rw [mem_lang_iff_yields, mem_lang_iff_yields]
  constructor
  · rintro ⟨k, hk⟩
    have h := leftCornerCFG_sound hk
    cases h with
    | cons hs hnil =>
        cases hnil
        simpa [leftCornerCFG, LCInterpSym] using hs
  · rintro ⟨k, hk⟩
    simpa [leftCornerCFG] using
      leftCornerCFG_complete hcnf k hk G.start [] (start_mem_allNTs G) (Or.inl ⟨rfl, rfl⟩)

/-- Predicate selecting all `lc` rules in `leftCornerCFG G` for the single unfolding pass. -/
def isLCRule {M T : Type} (r : Rule (LC2NT M) T) : Bool :=
  match r.lhs with
  | .lc _ _ => true
  | .base _ => false

/-- Converts any CNF grammar `G` into strict `2`-GNF (`|α| ≤ 2`) by unfolding the leading
`base C` nonterminal in every `lc` rule of `leftCornerCFG G` once. -/
def cnfToGNF2 {M T : Type} [DecidableEq M] [DecidableEq T]
    (G : GreibCFG M T) : GreibCFG (LC2NT M) T :=
  unfoldLeading isLCRule (leftCornerCFG G)

/-- `cnfToGNF2 G` is always in strict `2`-GNF (`IsGNF2`: every rule has `A → a α` with `|α| ≤ 2`). -/
theorem cnfToGNF2_isGNF2 {M T : Type} [DecidableEq M] [DecidableEq T] (G : GreibCFG M T) :
    IsGNF2 (cnfToGNF2 G) := by
  intro r' hr'
  rcases mem_unfoldLeading_rules_iff.mp hr' with
    ⟨r, hr, hp, hreq⟩ | ⟨r, hr, hp, ⟨hnot, hreq⟩ | ⟨X, β, r₂, hrhs, hr₂, hX, hreq⟩⟩
  · subst hreq
    rcases mem_leftCornerCFG_rules_iff.mp hr with
      ⟨B, a, _, rfl | ⟨A, _, rfl⟩⟩ | ⟨D, B, C, _, rfl | ⟨A, _, rfl⟩⟩
    · exact ⟨a, [], rfl, by simp⟩
    · exact ⟨a, [.lc A B], rfl, by simp⟩
    · simp [isLCRule] at hp
    · simp [isLCRule] at hp
  · subst hreq
    rcases mem_leftCornerCFG_rules_iff.mp hr with
      ⟨B, a, _, rfl | ⟨A, _, rfl⟩⟩ | ⟨D, B, C, _, rfl | ⟨A, _, rfl⟩⟩
    · exact ⟨a, [], rfl, by simp⟩
    · exact ⟨a, [.lc A B], rfl, by simp⟩
    · exact absurd rfl (hnot (.base C) [])
    · exact absurd rfl (hnot (.base C) [Sym.nt (.lc A D)])
  · subst hreq
    -- `r` is an `lc` rule with RHS `[base C]` or `[base C, lc A D]`, and `r₂` is a `base` rule.
    have hX_base : ∃ C, X = .base C ∧ (β = [] ∨ ∃ E F, β = [Sym.nt (.lc E F)]) := by
      rcases mem_leftCornerCFG_rules_iff.mp hr with
        ⟨_, _, _, rfl | ⟨_, _, rfl⟩⟩ | ⟨D, B, C, _, rfl | ⟨A, _, rfl⟩⟩
      · simp [isLCRule] at hp
      · simp [isLCRule] at hp
      · injection hrhs with h1 h2
        exact ⟨C, (Sym.nt.inj h1).symm, Or.inl h2.symm⟩
      · injection hrhs with h1 h2
        exact ⟨C, (Sym.nt.inj h1).symm, Or.inr ⟨A, D, h2.symm⟩⟩
    obtain ⟨C, rfl, hβ⟩ := hX_base
    rcases mem_leftCornerCFG_rules_iff.mp hr₂ with
      ⟨E, a, _, rfl | ⟨F, _, rfl⟩⟩ | ⟨_, _, _, _, rfl | ⟨_, _, rfl⟩⟩
    · rcases hβ with rfl | ⟨P, Q, rfl⟩
      · exact ⟨a, [], rfl, by simp⟩
      · exact ⟨a, [.lc P Q], rfl, by simp⟩
    · rcases hβ with rfl | ⟨P, Q, rfl⟩
      · exact ⟨a, [.lc F E], rfl, by simp⟩
      · exact ⟨a, [.lc F E, .lc P Q], rfl, by simp⟩
    · cases hX
    · cases hX

/-- `cnfToGNF2 G` generates `lang G` identically for any CNF grammar `G`. -/
theorem lang_cnfToGNF2 {M T : Type} [DecidableEq M] [DecidableEq T]
    {G : GreibCFG M T} (hcnf : IsCNF G) :
    lang (cnfToGNF2 G) = lang G := by
  rw [cnfToGNF2, lang_unfoldLeading, lang_leftCornerCFG hcnf]

/-- Complete strict `2`-GNF transformation for any context-free grammar `G` (via `toCNF` and
left-corner unfolding `cnfToGNF2`). -/
def toGNF2 {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    GreibCFG (LC2NT (BinNT (CNFWrapNT N T))) T :=
  cnfToGNF2 (toCNF G)

/-- **Strict `2`-GNF Structural Theorem:** `toGNF2 G` satisfies `IsGNF2` (`|α| ≤ 2` on every rule). -/
theorem greib65_toGNF2_isGNF2 {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    IsGNF2 (toGNF2 G) :=
  cnfToGNF2_isGNF2 (toCNF G)

/-- **Strict `2`-GNF Exact Language Theorem:** `lang (toGNF2 G) = lang G \ {[]}`. -/
theorem greib65_toGNF2_lang_eq {N T : Type} [DecidableEq N] [DecidableEq T] (G : GreibCFG N T) :
    lang (toGNF2 G) = lang G \ {[]} := by
  rw [toGNF2, lang_cnfToGNF2 (toCNF_isCNF G), lang_toCNF]

end PNP.Greib65GreibachTransformCore
