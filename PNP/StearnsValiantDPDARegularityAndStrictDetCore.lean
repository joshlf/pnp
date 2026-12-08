/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.DFA
import Mathlib.Computability.Language
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PNP.BinaryDCFLSeparationAndLLHierarchyTheorem
import PNP.SenizerguesStirlingJancarDPDAEquivCore
import PNP.Knuth65LRGrammarAndHandleCore
import PNP.Knuth65LRkDPDAHelpers
import PNP.Knuth65LRkDPDAEquivalenceTheorem

/-!
# Stearns–Valiant Regularity, Finite-Turn DPDA, & Harrison–Havel Strict Deterministic Grammars

This module develops four central structural and decidability theorems for deterministic pushdown
automata (`DPDA`) and deterministic context-free grammars:

1. **Predictive Stack-Summary DPDA for `LL(k) ⊆ DCFL = LR(1)`:**
   - Proves `llk_subset_atlasDCFL` and `llk_subset_lrk_and_dcfl` via a stack-annotated `FIRST_k`
     lookahead predictive DPDA, with no productivity or non-emptiness side conditions.
2. **Stearns (1967) & Valiant (1975) Regularity Decidability (`doi:10.1016/s0019-9958(67)90591-8`,
   `doi:10.1145/321864.321865`), State Succinctness, & One-Counter DPDA:**
   - Constructs the stack-height-bounded DPDA-to-DFA compiler `dpdaBoundedToDFA`, defines the
     primitive-recursive doubly-exponential bound `valiant75Bound`, and proves cutoff-certified
     regularity, `DFA` equivalence, `LL(k)` equivalence, and one-counter equivalence decidability
     via `PNP.SenizerguesStirlingJancarDPDAEquivCore`.
   - Proves state succinctness separations: a `2`-state, `(n + 2)`-stack-symbol DPDA for unary
     `{true^{2^n}}` vs. `≥ 2^n + 1` DFA states, an `(n + 2)`-state, `3`-stack-symbol DPDA for
     `{u ++ u.reverse | |u| = n}` vs. `≥ 2^n` DFA states, and the doubly-exponential `≥ 2^{2^n}`
     DFA lower bound at stack height `2^n` matching Valiant's `|Γ|^H` blowup mechanism.
   - Formalizes `IsOneCounterPDA` / `IsOneCounterDCFL` and proves `regular_subset_oneCounter` and
     `oneCounter_subset_dcfl` (strict separations `REG ⊊ OneCounter ⊊ DCFL` are proved in
     `PNP.DPDADecidabilityAndBinaryDCFLAtlas`).
3. **Valiant (1974) Finite-Turn DPDA (`doi:10.1016/s0019-9958(74)90839-0`):**
   - Formalizes `IsKTurnDPDA` and `IsKTurnDCFL` for arbitrary turn budget `k : ℕ`, strictly
     generalizing and deducting `nielstron/langlib@54e073a8` `OneTurnDPDA` (`k = 1`).
   - Constructs the explicit `k`-turn family `L_kTurn k` (`k` concatenated `0^n 1^n 2` blocks),
     proves `L_kTurn_one_not_regular` (`REG ⊊ 1-turn`), and bridges finite-turn DPDAs to `DetFOG`
     cutoff-certified equivalence decidability.
4. **Harrison–Havel (1973) Strict Deterministic Grammars (`doi:10.1016/s0022-0000(73)80008-x`):**
   - Formalizes strict deterministic partitions (`StrictDetPartition`, `IsStrictDetGrammar`,
     `IsStrictDetLanguage`), proves `strictDet_prefix_free` and `strictDet_unambiguous`, and proves
     the exact bidirectional characterization `harrison_havel_73_strictDet_iff_emptyStack_dpda`
     between strict deterministic grammars and empty-stack deterministic PDAs without endmarkers.
-/

namespace PNP.StearnsValiantStrictDet
open PNP.BinaryDCFL
open PNP.Knuth65LRGrammarAndHandleCore
open PNP.Knuth65LRkDPDAHelpers
open PNP.Knuth65LRkDPDAEquivalenceTheorem

open PNP.SenizerguesStirlingJancarDPDAEquivCore
  (WillEpsLoop not_willEpsLoop_nil willEpsLoop_cons_iff willEpsLoop_false_of_accepting
   pdaDerivesN_trans pdaDerivesN_split_last pdaDerivesN_det_sub pdaDerivesN_det_split_to_empty
   runSteps_add atlasToKnuthDPDA atlasToKnuthDPDA_accepts_iff atlasDCFL_subset_knuthDCFL)

/-! ### Predictive Stack-Summary DPDA for `LL(k) ⊆ DCFL = LR(1)` -/
section LLkToDCFL

/-- Lookahead buffer of length at most `k` over terminal alphabet `T`. -/
abbrev LookaheadBuf (T : Type) (k : ℕ) := { l : List T // l.length ≤ k }

-- `Fintype` instance for `LookaheadBuf T k` via injection into `Fin k → Option T`.
noncomputable instance instFintypeLookaheadBuf {T : Type} [Fintype T] [DecidableEq T] (k : ℕ) :
    Fintype (LookaheadBuf T k) :=
  Fintype.ofInjective (fun (b : LookaheadBuf T k) (i : Fin k) => b.1[i.1]?) fun b₁ b₂ h => by
    apply Subtype.ext; apply List.ext_getElem?; intro i
    by_cases hi : i < k
    · exact congrFun h ⟨i, hi⟩
    · rw [List.getElem?_eq_none (by have := b₁.2; omega), List.getElem?_eq_none (by have := b₂.2; omega)]

/-- First-`k` lookahead truncated to a `LookaheadBuf T k`. -/
def firstKBuf {T : Type} (k : ℕ) (w : List T) : LookaheadBuf T k := ⟨firstK k w, by simp [firstK]⟩

/-- Finite set of all `firstK k w` strings derivable by leftmost derivations from `β`. -/
noncomputable def firstKSet {N T : Type} [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (β : List (Sym N T)) : Finset (LookaheadBuf T k) :=
  letI := Classical.propDecidable
  Finset.univ.filter fun u => ∃ w : List T, LeftmostDeriv G β (ofTerminals w) ∧ firstK k w = u.1

private theorem firstK_append_firstK {T : Type} (k : ℕ) (w₁ w₂ : List T) :
    firstK k (w₁ ++ w₂) = firstK k (firstK k w₁ ++ firstK k w₂) := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < k
  · simp only [firstK, List.getElem?_take_of_lt hi]
    by_cases h1 : i < w₁.length
    · rw [List.getElem?_append_left h1, List.getElem?_append_left (by simp; omega),
        List.getElem?_take_of_lt hi]
    · rw [List.getElem?_append_right (Nat.le_of_not_lt h1),
        List.getElem?_append_right (by simp; omega), List.length_take,
        Nat.min_eq_right (by omega), List.getElem?_take_of_lt (by omega)]
  · simp only [firstK]
    rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

private theorem leftmostStep_append_right {N T : Type} {G : LRGrammar N T}
    {u v : List (Sym N T)} (w : List (Sym N T)) (h : LeftmostStep G u v) :
    LeftmostStep G (u ++ w) (v ++ w) := by
  rcases h with ⟨pre, p, suf, hp, rfl, rfl⟩
  exact ⟨pre, p, suf ++ w, hp, by simp [List.append_assoc], by simp [List.append_assoc]⟩

private theorem leftmostDeriv_append_right {N T : Type} {G : LRGrammar N T}
    {u v : List (Sym N T)} (w : List (Sym N T)) (h : LeftmostDeriv G u v) :
    LeftmostDeriv G (u ++ w) (v ++ w) := by
  induction h with | refl => exact .refl | tail _ hst ih => exact ih.tail (leftmostStep_append_right w hst)

private theorem leftmostStep_ofTerminals_append {N T : Type} {G : LRGrammar N T}
    (u : List T) {v₁ v₂ : List (Sym N T)} (h : LeftmostStep G v₁ v₂) :
    LeftmostStep G (ofTerminals u ++ v₁) (ofTerminals u ++ v₂) := by
  rcases h with ⟨pre, p, suf, hp, rfl, rfl⟩
  exact ⟨u ++ pre, p, suf, hp, by simp [ofTerminals_append, List.append_assoc],
    by simp [ofTerminals_append, List.append_assoc]⟩

private theorem leftmostDeriv_ofTerminals_append {N T : Type} {G : LRGrammar N T}
    (u : List T) {v₁ v₂ : List (Sym N T)} (h : LeftmostDeriv G v₁ v₂) :
    LeftmostDeriv G (ofTerminals u ++ v₁) (ofTerminals u ++ v₂) := by
  induction h with | refl => exact .refl | tail _ hst ih => exact ih.tail (leftmostStep_ofTerminals_append u hst)

private theorem leftmostDeriv_ofTerminals_eq {N T : Type} {G : LRGrammar N T}
    {w : List T} {v : List (Sym N T)} (h : LeftmostDeriv G (ofTerminals w) v) :
    v = ofTerminals w := by
  induction h with
  | refl => rfl
  | tail _ hst ih =>
      subst ih; rcases hst with ⟨_, p, _, _, heq, _⟩
      exact False.elim (not_nt_mem_ofTerminals p.lhs w (by rw [heq]; simp))

private theorem all_tm_eq_ofTerminals {N T : Type} :
    ∀ (l : List (Sym N T)), (∀ s ∈ l, ∃ t : T, s = .tm t) → ∃ w : List T, l = ofTerminals w
  | [], _ => ⟨[], rfl⟩
  | x :: xs, hall => by
      rcases hall x (by simp) with ⟨t, rfl⟩
      rcases all_tm_eq_ofTerminals xs (fun s hs => hall s (by simp [hs])) with ⟨ws, hws⟩
      exact ⟨t :: ws, by simp [ofTerminals_cons, hws]⟩

private theorem leftmostDeriv_split_append {N T : Type} {G : LRGrammar N T}
    (α β : List (Sym N T)) (w : List T) :
    LeftmostDeriv G (α ++ β) (ofTerminals w) ↔
      ∃ w₁ w₂ : List T, w = w₁ ++ w₂ ∧
        LeftmostDeriv G α (ofTerminals w₁) ∧ LeftmostDeriv G β (ofTerminals w₂) := by
  constructor
  · intro h
    have aux : ∀ {s₁ s₂ : List (Sym N T)}, LeftmostDeriv G s₁ s₂ →
        ∀ (α' β' : List (Sym N T)), s₁ = α' ++ β' → s₂ = ofTerminals w →
          ∃ w₁ w₂ : List T, w = w₁ ++ w₂ ∧
            LeftmostDeriv G α' (ofTerminals w₁) ∧ LeftmostDeriv G β' (ofTerminals w₂) := by
      intro s₁ s₂ hd
      induction hd using Relation.ReflTransGen.head_induction_on with
      | refl =>
          intro α' β' h1 h2; rw [h1] at h2
          have hall : ∀ s ∈ α' ++ β', ∃ t : T, s = .tm t := fun s hs => by
            rw [h2] at hs; rcases List.mem_map.mp hs with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
          rcases all_tm_eq_ofTerminals α' (fun s hs => hall s (List.mem_append_left _ hs)) with ⟨w₁, rfl⟩
          rcases all_tm_eq_ofTerminals β' (fun s hs => hall s (List.mem_append_right _ hs)) with ⟨w₂, rfl⟩
          rw [← ofTerminals_append] at h2
          exact ⟨w₁, w₂, ofTerminals_injective h2.symm, .refl, .refl⟩
      | head hst _ ih =>
          intro α' β' h1 h2; subst h1
          rcases hst with ⟨pre, p, suf, hp, heq, rfl⟩
          by_cases hlen : pre.length < α'.length
          · have hpre : α'.take pre.length = ofTerminals pre := by
              have htk := congrArg (List.take pre.length) heq
              rw [List.take_append_of_le_length (le_of_lt hlen), List.append_assoc,
                List.take_left' (ofTerminals_length pre)] at htk
              exact htk
            have hdrop := congrArg (List.drop pre.length) heq
            rw [List.drop_append_of_le_length (le_of_lt hlen), List.append_assoc,
              List.drop_left' (ofTerminals_length pre)] at hdrop
            cases hdα : α'.drop pre.length with
            | nil => have := congrArg List.length hdα; simp at this; omega
            | cons x xs =>
                rw [hdα, List.cons_append, List.cons_append, List.cons.injEq] at hdrop
                obtain ⟨rfl, hsuf⟩ := hdrop
                have hα' : α' = ofTerminals pre ++ [.nt p.lhs] ++ xs := by
                  have hre := List.take_append_drop pre.length α'
                  rw [hpre, hdα] at hre; simpa [List.append_assoc] using hre.symm
                subst hsuf
                rcases ih (ofTerminals pre ++ p.rhs ++ xs) β' (by simp [List.append_assoc]) h2 with
                  ⟨w₁, w₂, hw, d1, d2⟩
                exact ⟨w₁, w₂, hw, .head ⟨pre, p, xs, hp, hα', rfl⟩ d1, d2⟩
          · have hge : α'.length ≤ pre.length := Nat.le_of_not_gt hlen
            have hαeq : α' = ofTerminals (pre.take α'.length) := by
              have htk := congrArg (List.take α'.length) heq
              rw [List.take_left, List.append_assoc,
                List.take_append_of_le_length (by rw [ofTerminals_length]; exact hge)] at htk
              simpa [ofTerminals, List.map_take] using htk
            have hdrop := congrArg (List.drop α'.length) heq
            rw [List.drop_left, List.append_assoc,
              List.drop_append_of_le_length (by rw [ofTerminals_length]; exact hge)] at hdrop
            have hβst : LeftmostStep G β' (ofTerminals (pre.drop α'.length) ++ p.rhs ++ suf) :=
              ⟨pre.drop α'.length, p, suf, hp,
                by simpa [ofTerminals, List.map_drop, List.append_assoc] using hdrop, rfl⟩
            have hrew : ofTerminals pre ++ p.rhs ++ suf =
                α' ++ (ofTerminals (pre.drop α'.length) ++ p.rhs ++ suf) := by
              have hp0 : ofTerminals (N := N) pre = α' ++ ofTerminals (pre.drop α'.length) := by
                calc ofTerminals (N := N) pre
                    = ofTerminals (pre.take α'.length ++ pre.drop α'.length) := by
                        rw [List.take_append_drop]
                  _ = ofTerminals (pre.take α'.length) ++ ofTerminals (pre.drop α'.length) :=
                        ofTerminals_append _ _
                  _ = α' ++ ofTerminals (pre.drop α'.length) := by rw [← hαeq]
              simp only [hp0, List.append_assoc]
            rcases ih α' (ofTerminals (pre.drop α'.length) ++ p.rhs ++ suf) hrew h2 with
              ⟨w₁, w₂, hw, d1, d2⟩
            exact ⟨w₁, w₂, hw, d1, .head hβst d2⟩
    exact aux h α β rfl rfl
  · rintro ⟨w₁, w₂, rfl, d1, d2⟩
    exact (leftmostDeriv_append_right β d1).trans
      (by rw [ofTerminals_append]; exact leftmostDeriv_ofTerminals_append w₁ d2)

/-- Combine two `FIRST_k` lookahead sets by concatenation truncated to length `k`. -/
def combineFirstK {T : Type} [DecidableEq T] (k : ℕ)
    (S₁ S₂ : Finset (LookaheadBuf T k)) : Finset (LookaheadBuf T k) :=
  S₁.biUnion fun u₁ => S₂.image fun u₂ => firstKBuf k (u₁.1 ++ u₂.1)

private theorem firstKSet_nil {N T : Type} [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) : firstKSet G k [] = {⟨[], Nat.zero_le k⟩} := by
  ext ⟨u, hu⟩
  simp only [firstKSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Subtype.ext_iff]
  constructor
  · rintro ⟨w, hd, rfl⟩
    obtain rfl : w = [] := ofTerminals_injective (leftmostDeriv_ofTerminals_eq (w := []) (by simpa using hd))
    simp [firstK]
  · rintro rfl; exact ⟨[], .refl, by simp [firstK]⟩

private theorem firstKSet_append {N T : Type} [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (α β : List (Sym N T)) :
    firstKSet G k (α ++ β) = combineFirstK k (firstKSet G k α) (firstKSet G k β) := by
  ext ⟨u, hu⟩
  simp only [firstKSet, combineFirstK, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_biUnion, Finset.mem_image, Subtype.ext_iff, firstKBuf]
  constructor
  · rintro ⟨w, hd, rfl⟩
    rcases (leftmostDeriv_split_append α β w).mp hd with ⟨w₁, w₂, rfl, d1, d2⟩
    exact ⟨firstKBuf k w₁, ⟨w₁, d1, rfl⟩, firstKBuf k w₂, ⟨w₂, d2, rfl⟩, (firstK_append_firstK k w₁ w₂).symm⟩
  · rintro ⟨u₁, ⟨w₁, d1, h1⟩, u₂, ⟨w₂, d2, h2⟩, hEq⟩
    refine ⟨w₁ ++ w₂, (leftmostDeriv_split_append α β (w₁ ++ w₂)).mpr ⟨w₁, w₂, rfl, d1, d2⟩, ?_⟩
    rw [firstK_append_firstK, h1, h2, hEq]

/-- Fold `combineFirstK` across a symbol list above a suffix lookahead set `fTail`. -/
noncomputable def foldFirstK {N T : Type} [Fintype T] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) : List (Sym N T) → Finset (LookaheadBuf T k) → Finset (LookaheadBuf T k)
  | [], fTail => fTail | X :: rest, fTail => combineFirstK k (firstKSet G k [X]) (foldFirstK G k rest fTail)

private theorem foldFirstK_eq {N T : Type} [Fintype T] [DecidableEq T] (G : LRGrammar N T) (k : ℕ) :
    ∀ (α β : List (Sym N T)), foldFirstK G k α (firstKSet G k β) = firstKSet G k (α ++ β)
  | [], _ => rfl
  | X :: rest, β => by
      simp only [foldFirstK, List.cons_append]
      rw [foldFirstK_eq G k rest β, ← firstKSet_append G k [X] (rest ++ β)]; rfl

/-- Finite set of grammar symbols appearing as `G.start` or on any production RHS of `G`. -/
def usedSyms {N T : Type} [DecidableEq N] [DecidableEq T] (G : LRGrammar N T) : Finset (Sym N T) :=
  {.nt G.start} ∪ G.prods.toFinset.biUnion fun p => p.rhs.toFinset

/-- Finite subtype of stack symbols ever pushed by `llkPredPDA G k`. -/
abbrev UsedSym {N T : Type} [DecidableEq N] [DecidableEq T] (G : LRGrammar N T) :=
  { X : Sym N T // X ∈ usedSyms G }

private theorem mem_usedSyms_start {N T : Type} [DecidableEq N] [DecidableEq T] (G : LRGrammar N T) :
    Sym.nt G.start ∈ usedSyms G := by simp [usedSyms]

private theorem mem_usedSyms_rhs {N T : Type} [DecidableEq N] [DecidableEq T] {G : LRGrammar N T}
    {p : ProdRule N T} (hp : p ∈ G.prods) {X : Sym N T} (hX : X ∈ p.rhs) : X ∈ usedSyms G := by
  simp only [usedSyms, Finset.mem_union, Finset.mem_biUnion, List.mem_toFinset]
  exact Or.inr ⟨p, hp, hX⟩

/-- Annotate a symbol list whose elements lie in `usedSyms G` with `FIRST_k` suffix sets. -/
noncomputable def annotateLLPush {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) :
    (l : List (Sym N T)) → (∀ X ∈ l, X ∈ usedSyms G) → Finset (LookaheadBuf T k) →
    List (Option (UsedSym G × Finset (LookaheadBuf T k)))
  | [], _, _ => []
  | X :: rest, hmem, fTail =>
      some (⟨X, hmem X (by simp)⟩, foldFirstK G k rest fTail) ::
        annotateLLPush G k rest (fun Y hY => hmem Y (by simp [hY])) fTail

/-- Full annotated stack with bottom sentinel `none` for `llkPredPDA`. -/
noncomputable def annotateLLStack {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (β : List (Sym N T)) (hβ : ∀ X ∈ β, X ∈ usedSyms G) :
    List (Option (UsedSym G × Finset (LookaheadBuf T k))) :=
  annotateLLPush G k β hβ (firstKSet G k []) ++ [none]

private theorem annotateLLPush_append {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) :
    ∀ (α β : List (Sym N T)) (hα : ∀ X ∈ α, X ∈ usedSyms G) (hβ : ∀ X ∈ β, X ∈ usedSyms G),
      annotateLLPush G k α hα (firstKSet G k β) ++ annotateLLStack G k β hβ =
        annotateLLStack G k (α ++ β) (fun X hX => by
          rcases List.mem_append.mp hX with h1 | h2; exact hα X h1; exact hβ X h2)
  | [], _, _, _ => rfl
  | X :: rest, β, hα, hβ => by
      simp only [annotateLLPush, annotateLLStack, List.cons_append, List.cons.injEq]
      exact ⟨by rw [foldFirstK_eq, foldFirstK_eq, List.append_nil],
        by simpa [annotateLLStack] using
          annotateLLPush_append G k rest β (fun Y hY => hα Y (by simp [hY])) hβ⟩

/-- Control states for the `k`-lookahead top-down predictive DPDA `llkPredPDA`. -/
inductive LLState (T : Type) (k : ℕ) where | init | run (buf : LookaheadBuf T k) (eof : Bool) | done
  deriving DecidableEq

-- `Fintype` instance for `LLState`.
noncomputable instance instFintypeLLState {T : Type} [Fintype T] [DecidableEq T] (k : ℕ) :
    Fintype (LLState T k) :=
  Fintype.ofEquiv (Unit ⊕ (LookaheadBuf T k × Bool) ⊕ Unit)
    ⟨fun | .inl () => .init | .inr (.inl (b, e)) => .run b e | .inr (.inr ()) => .done,
     fun | .init => .inl () | .run b e => .inr (.inl (b, e)) | .done => .inr (.inr ()),
     fun | .inl () | .inr (.inl (_, _)) | .inr (.inr ()) => rfl, fun | .init | .run _ _ | .done => rfl⟩

/-- Candidate productions of `A` whose `FIRST_k(p.rhs ++ β)` contains lookahead `buf`. -/
noncomputable def llkCandidates {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (A : N) (fTail : Finset (LookaheadBuf T k))
    (buf : LookaheadBuf T k) : Finset (ProdRule N T) :=
  G.prods.toFinset.filter fun p => p.lhs = A ∧ buf ∈ combineFirstK k (firstKSet G k p.rhs) fTail

/-- Next-state helper for matching terminal `t` against lookahead buffer `buf`. -/
def llkPopBuf {T : Type} [DecidableEq T] {k : ℕ} (buf : LookaheadBuf T k) (t : T) :
    Option (LookaheadBuf T k) :=
  match hb : buf.1 with
  | [] => none
  | t' :: rest =>
      if t' = t then some ⟨rest, by have := buf.2; rw [hb] at this; simp at this; omega⟩ else none

private theorem llkPopBuf_cons_eq {T : Type} [DecidableEq T] {k : ℕ} {buf : LookaheadBuf T k}
    {t : T} {rest : List T} (hb : buf.1 = t :: rest) :
    llkPopBuf buf t = some ⟨rest, by have := buf.2; rw [hb] at this; simp at this; omega⟩ := by
  unfold llkPopBuf; split
  · simp_all
  · rename_i t' rest' hb'; rw [hb] at hb'; cases hb'; simp

private theorem llkPopBuf_eq_some {T : Type} [DecidableEq T] {k : ℕ} {buf buf' : LookaheadBuf T k}
    {t : T} (h : llkPopBuf buf t = some buf') : buf.1 = t :: buf'.1 := by
  unfold llkPopBuf at h; split at h
  · cases h
  · rename_i t' rest hb; split_ifs at h with ht
    · subst ht; cases h; exact hb

/-- Single-nonterminal expansion step for `llkPredPDA`, returning at most one production push. -/
noncomputable def llkExpandNT {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (buf : LookaheadBuf T k) (eof : Bool) (A : N)
    (fTail : Finset (LookaheadBuf T k)) :
    Finset (LLState T k × List (Option (UsedSym G × Finset (LookaheadBuf T k)))) :=
  let S := llkCandidates G k A fTail buf
  if hcard : S.card = 1 then
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hpG : hne.choose ∈ G.prods := by
      have hm := hne.choose_spec
      exact List.mem_toFinset.mp (Finset.mem_filter.mp hm).1
    {(.run buf eof, annotateLLPush G k hne.choose.rhs (fun X hX => mem_usedSyms_rhs hpG hX) fTail)}
  else ∅

private theorem finset_choose_eq_of_eq_singleton {α : Type*} {S : Finset α} {x : α}
    (h : S = {x}) (hne : S.Nonempty) : hne.choose = x :=
  Finset.mem_singleton.mp (h ▸ hne.choose_spec)

private theorem llkExpandNT_card_le_one {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (buf : LookaheadBuf T k) (eof : Bool) (A : N)
    (fTail : Finset (LookaheadBuf T k)) : (llkExpandNT G k buf eof A fTail).card ≤ 1 := by
  unfold llkExpandNT; dsimp only; split_ifs <;> simp

private theorem llkExpandNT_eq_singleton {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (buf : LookaheadBuf T k) (eof : Bool) (A : N)
    (fTail : Finset (LookaheadBuf T k)) {p : ProdRule N T} (hpG : p ∈ G.prods)
    (hS : llkCandidates G k A fTail buf = {p}) :
    llkExpandNT G k buf eof A fTail =
      {(.run buf eof, annotateLLPush G k p.rhs (fun _ hX => mem_usedSyms_rhs hpG hX) fTail)} := by
  have hcard : (llkCandidates G k A fTail buf).card = 1 := by rw [hS, Finset.card_singleton]
  unfold llkExpandNT; dsimp only; simp only [hcard, ↓reduceDIte]
  have hch : (Finset.card_pos.mp (by omega : 0 < (llkCandidates G k A fTail buf).card)).choose = p :=
    finset_choose_eq_of_eq_singleton hS _
  congr 1; ext1; · rfl
  · simp only [hch]

/-- Top-down `k`-lookahead predictive deterministic PDA (`k ≥ 1`) for an `LL(k)` grammar `G`. -/
noncomputable def llkPredPDA {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) :
    PDA (T ⊕ Unit) (LLState T k) (Option (UsedSym G × Finset (LookaheadBuf T k))) where
  start := .init
  startStack := none
  step st aOpt top := match aOpt, st, top with
    | none, .init, none =>
        {(.run ⟨[], Nat.zero_le k⟩ false,
          annotateLLStack G k [.nt G.start] (fun X hX => by simp at hX; subst hX; exact mem_usedSyms_start G))}
    | some (.inl a), .run buf false, top =>
        if hlt : buf.1.length < k then {(.run ⟨buf.1 ++ [a], by simp; omega⟩ false, [top])} else ∅
    | some (.inr ()), .run buf false, top => if buf.1.length < k then {(.run buf true, [top])} else ∅
    | none, .run buf eof, top =>
        if buf.1.length < k ∧ eof = false then ∅
        else match top with
          | none => if buf.1 = [] ∧ eof = true then {(.done, [])} else ∅
          | some (⟨.tm t, _⟩, _) =>
              match llkPopBuf buf t with | some buf' => {(.run buf' eof, [])} | none => ∅
          | some (⟨.nt A, _⟩, fTail) => llkExpandNT G k buf eof A fTail
    | _, _, _ => ∅

private theorem llkPredPDA_det {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) : (llkPredPDA G k).IsDeterministic := by
  refine ⟨fun st top => ?_, fun st a top => ?_, fun st top hne a => ?_⟩
  · cases st with
    | init => cases top <;> simp [llkPredPDA]
    | done => simp [llkPredPDA]
    | run buf eof =>
        dsimp only [llkPredPDA]
        by_cases hcond : buf.1.length < k ∧ eof = false
        · simp [hcond]
        · simp only [hcond, ↓reduceIte]
          cases top with
          | none => split_ifs <;> simp
          | some x => rcases x with ⟨⟨s, _⟩, fTail⟩; cases s with
            | tm t => cases hpop : llkPopBuf buf t <;> simp [hpop]
            | nt A => exact llkExpandNT_card_le_one G k buf eof A fTail
  · cases st with
    | init | done => simp [llkPredPDA]
    | run buf eof =>
        cases eof with
        | true => cases a <;> simp [llkPredPDA]
        | false => cases a with
          | inl _ => dsimp only [llkPredPDA]; split_ifs <;> simp
          | inr u => cases u; dsimp only [llkPredPDA]; split_ifs <;> simp
  · cases st with
    | init | done => simp [llkPredPDA]
    | run buf eof => cases eof with
      | true => cases a <;> simp [llkPredPDA]
      | false =>
          dsimp only [llkPredPDA] at hne
          by_cases hlt : buf.1.length < k ∧ false = false
          · simp [hlt] at hne
          · have hge : ¬ buf.1.length < k := fun h => hlt ⟨h, rfl⟩
            cases a with | inl _ => simp [llkPredPDA, hge] | inr u => cases u; simp [llkPredPDA, hge]

private theorem llkPredPDA_done_sound {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) :
    ∀ {n : ℕ} {inp : List (T ⊕ Unit)} {s : List (Option (UsedSym G × Finset (LookaheadBuf T k)))}
      {qf : LLState T k},
      PDADerivesN (llkPredPDA G k) n ⟨.done, inp, s⟩ ⟨qf, [], []⟩ → inp = [] ∧ s = []
  | 0, _, _, _, h0 => by cases h0; exact ⟨rfl, rfl⟩
  | _ + 1, _, _, _, h => by cases h with | succ h1 _ => cases h1 <;> simp [llkPredPDA] at *

private theorem llkPredPDA_sound {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) :
    ∀ (n : ℕ) (buf : LookaheadBuf T k) (eof : Bool) (inp : List (T ⊕ Unit))
      (β : List (Sym N T)) (hβ : ∀ X ∈ β, X ∈ usedSyms G) (qf : LLState T k),
      PDADerivesN (llkPredPDA G k) n ⟨.run buf eof, inp, annotateLLStack G k β hβ⟩ ⟨qf, [], []⟩ →
      (eof = false → ∃ rem : List T, inp = endMarkerEncode rem ∧ LeftmostDeriv G β (ofTerminals (buf.1 ++ rem))) ∧
      (eof = true → inp = [] ∧ LeftmostDeriv G β (ofTerminals buf.1)) := by
  intro n; induction n with
  | zero =>
      intro buf eof inp β hβ qf h0
      generalize hc : PDAConfig.mk (LLState.run buf eof) inp (annotateLLStack G k β hβ) = c at h0
      cases h0; exfalso; have hs := congrArg PDAConfig.stack hc
      cases β <;> simp [annotateLLStack, annotateLLPush] at hs
  | succ m ih =>
      intro buf eof inp β hβ qf hn
      generalize hst0 : annotateLLStack G k β hβ = stk0 at hn
      cases hn with | succ hst hrem => cases hst with
      | @consume _ _ tok inp' top s' _ hm =>
          cases eof with
          | true => simp [llkPredPDA] at hm
          | false => cases tok with
            | inl a =>
                dsimp only [llkPredPDA] at hm; split_ifs at hm with hlt
                · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                  have hrem' : PDADerivesN (llkPredPDA G k) m
                      ⟨.run ⟨buf.1 ++ [a], by simp; omega⟩ false, inp', annotateLLStack G k β hβ⟩ ⟨qf, [], []⟩ := by
                    simpa [hst0] using hrem
                  rcases (ih _ false inp' β hβ qf hrem').1 rfl with ⟨rem, rfl, hd⟩
                  exact ⟨fun _ => ⟨a :: rem, rfl, by simpa [List.append_assoc] using hd⟩, fun h => by cases h⟩
                · exact False.elim (Finset.notMem_empty _ hm)
            | inr u =>
                cases u; dsimp only [llkPredPDA] at hm; split_ifs at hm with hlt
                · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                  have hrem' : PDADerivesN (llkPredPDA G k) m
                      ⟨.run buf true, inp', annotateLLStack G k β hβ⟩ ⟨qf, [], []⟩ := by simpa [hst0] using hrem
                  rcases (ih buf true inp' β hβ qf hrem').2 rfl with ⟨rfl, hd⟩
                  exact ⟨fun _ => ⟨[], rfl, by simpa using hd⟩, fun h => by cases h⟩
                · exact False.elim (Finset.notMem_empty _ hm)
      | @epsilon _ _ _ top s' _ hm =>
          dsimp only [llkPredPDA] at hm
          by_cases hcond : buf.1.length < k ∧ eof = false
          · simp [hcond] at hm
          · simp only [hcond, ↓reduceIte] at hm
            cases β with
            | nil =>
                simp only [annotateLLStack, annotateLLPush, List.nil_append, List.cons.injEq] at hst0
                obtain ⟨rfl, rfl⟩ := hst0
                by_cases hbe : buf.1 = [] ∧ eof = true
                · simp only [hbe, and_self, ↓reduceIte] at hm; obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                  obtain ⟨rfl, _⟩ := llkPredPDA_done_sound G k hrem; obtain ⟨hb, he⟩ := hbe
                  exact ⟨(fun h => by rw [h] at he; cases he), (fun _ => ⟨rfl, by rw [hb]; exact .refl⟩)⟩
                · simp only [hbe, ↓reduceIte] at hm; exact False.elim (Finset.notMem_empty _ hm)
            | cons X rest =>
                simp only [annotateLLStack, annotateLLPush, List.cons_append, List.cons.injEq] at hst0
                obtain ⟨rfl, rfl⟩ := hst0
                have hrest : ∀ Y ∈ rest, Y ∈ usedSyms G := fun Y hY => hβ Y (by simp [hY])
                have hft : foldFirstK G k rest (firstKSet G k []) = firstKSet G k rest := by
                  rw [foldFirstK_eq, List.append_nil]
                cases X with
                | tm t =>
                    dsimp only at hm
                    cases hpop : llkPopBuf buf t with
                    | none => rw [hpop] at hm; exact False.elim (Finset.notMem_empty _ hm)
                    | some buf' =>
                        rw [hpop] at hm; obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                        have hb := llkPopBuf_eq_some hpop
                        have ih' := ih buf' eof inp rest hrest qf (by simpa [annotateLLStack] using hrem)
                        constructor
                        · intro he; rcases ih'.1 he with ⟨rem, rfl, hd⟩
                          exact ⟨rem, rfl, by rw [hb]; simpa [ofTerminals_cons, List.cons_append] using
                            leftmostDeriv_ofTerminals_append [t] hd⟩
                        · intro he; rcases ih'.2 he with ⟨rfl, hd⟩
                          exact ⟨rfl, by rw [hb]; simpa [ofTerminals_cons] using
                            leftmostDeriv_ofTerminals_append [t] hd⟩
                | nt A =>
                    dsimp only at hm; unfold llkExpandNT at hm; dsimp only at hm; split_ifs at hm with hcard
                    · obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
                      have hne : (llkCandidates G k A (foldFirstK G k rest (firstKSet G k [])) buf).Nonempty :=
                        Finset.card_pos.mp (by omega)
                      let p : ProdRule N T := hne.choose
                      have hpMem : p ∈ llkCandidates G k A (foldFirstK G k rest (firstKSet G k [])) buf :=
                        hne.choose_spec
                      simp only [llkCandidates, Finset.mem_filter, List.mem_toFinset] at hpMem
                      obtain ⟨hpG, hpLhs, _⟩ := hpMem
                      have hrhs : ∀ Y ∈ p.rhs, Y ∈ usedSyms G := fun Y hY => mem_usedSyms_rhs hpG hY
                      have hall : ∀ Y ∈ p.rhs ++ rest, Y ∈ usedSyms G := fun Y hY => by
                        rcases List.mem_append.mp hY with h1 | h2; exact hrhs Y h1; exact hrest Y h2
                      have hstk : annotateLLPush G k p.rhs hrhs (foldFirstK G k rest (firstKSet G k [])) ++
                          (annotateLLPush G k rest hrest (firstKSet G k []) ++ [none]) =
                          annotateLLStack G k (p.rhs ++ rest) hall := by
                        rw [hft]; exact annotateLLPush_append G k p.rhs rest hrhs hrest
                      have hrem' : PDADerivesN (llkPredPDA G k) m
                          ⟨.run buf eof, inp, annotateLLStack G k (p.rhs ++ rest) hall⟩ ⟨qf, [], []⟩ :=
                        hstk ▸ hrem
                      have ih' := ih buf eof inp (p.rhs ++ rest) hall qf hrem'
                      have hstep : LeftmostStep G (.nt A :: rest) (p.rhs ++ rest) :=
                        ⟨[], p, rest, hpG, by rw [hpLhs]; rfl, rfl⟩
                      exact ⟨fun he => let ⟨rem, hr, hd⟩ := ih'.1 he; ⟨rem, hr, .head hstep hd⟩,
                        fun he => let ⟨hr, hd⟩ := ih'.2 he; ⟨hr, .head hstep hd⟩⟩
                    · exact False.elim (Finset.notMem_empty _ hm)

private theorem llkPredPDA_fillBuf {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (top : Option (UsedSym G × Finset (LookaheadBuf T k)))
    (s : List (Option (UsedSym G × Finset (LookaheadBuf T k)))) :
    ∀ (rem : List T) (buf : LookaheadBuf T k),
      ∃ (buf' : LookaheadBuf T k) (eof' : Bool) (rem' : List T),
        (buf'.1.length = k ∨ eof' = true) ∧ buf'.1 ++ rem' = buf.1 ++ rem ∧ (eof' = true → rem' = []) ∧
        PDADerives (llkPredPDA G k) ⟨.run buf false, endMarkerEncode rem, top :: s⟩
          ⟨.run buf' eof', if eof' then [] else endMarkerEncode rem', top :: s⟩ := by
  intro rem; induction rem with
  | nil =>
      intro buf; by_cases hlt : buf.1.length < k
      · refine ⟨buf, true, [], Or.inr rfl, by simp, fun _ => rfl, .single ?_⟩
        simpa [endMarkerEncode] using (PDAStep.consume (M := llkPredPDA G k) (q := .run buf false)
          (q' := .run buf true) (a := .inr ()) (w := []) (γ := top) (s := s) (pushed := [top])
          (by simp [llkPredPDA, hlt]))
      · exact ⟨buf, false, [], Or.inl (by have := buf.2; omega), rfl, fun h => (by cases h), .refl⟩
  | cons a rs ih =>
      intro buf; by_cases hlt : buf.1.length < k
      · let buf1 : LookaheadBuf T k := ⟨buf.1 ++ [a], by simp; omega⟩
        have hst : PDAStep (llkPredPDA G k) ⟨.run buf false, Sum.inl a :: endMarkerEncode rs, top :: s⟩
            ⟨.run buf1 false, endMarkerEncode rs, top :: s⟩ := by
          simpa using (PDAStep.consume (M := llkPredPDA G k) (q := .run buf false) (q' := .run buf1 false)
            (a := .inl a) (w := endMarkerEncode rs) (γ := top) (s := s) (pushed := [top])
            (by simp [llkPredPDA, hlt, buf1]))
        rcases ih buf1 with ⟨buf', eof', rem', hfull, happ, heof, drem⟩
        exact ⟨buf', eof', rem', hfull, by simpa [buf1, List.append_assoc] using happ, heof,
          .head (by simpa [endMarkerEncode] using hst) drem⟩
      · exact ⟨buf, false, a :: rs, Or.inl (by have := buf.2; omega), rfl, fun h => (by cases h), .refl⟩

private theorem llkPredPDA_consumeTerminals {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (hk : 1 ≤ k) :
    ∀ (u : List T) (β : List (Sym N T)) (huβ : ∀ X ∈ ofTerminals u ++ β, X ∈ usedSyms G)
      (hβ : ∀ X ∈ β, X ∈ usedSyms G) (buf : LookaheadBuf T k) (eof : Bool) (rem : List T),
      (eof = true → rem = []) → ∀ v : List T, buf.1 ++ rem = u ++ v →
      ∃ (buf' : LookaheadBuf T k) (eof' : Bool) (rem' : List T),
        (eof' = true → rem' = []) ∧ buf'.1 ++ rem' = v ∧
        PDADerives (llkPredPDA G k)
          ⟨.run buf eof, if eof then [] else endMarkerEncode rem, annotateLLStack G k (ofTerminals u ++ β) huβ⟩
          ⟨.run buf' eof', if eof' then [] else endMarkerEncode rem', annotateLLStack G k β hβ⟩ := by
  intro u; induction u with
  | nil => intro β _ hβ buf eof rem heof v hEq; exact ⟨buf, eof, rem, heof, by simpa using hEq, .refl⟩
  | cons t us ih =>
      intro β huβ hβ buf eof rem heof v hEq
      have husβ : ∀ X ∈ ofTerminals us ++ β, X ∈ usedSyms G := fun X hX => huβ X (by simp [ofTerminals_cons, hX])
      have htβ : ∀ X ∈ .tm t :: (ofTerminals us ++ β), X ∈ usedSyms G := by
        simpa [ofTerminals_cons, List.cons_append] using huβ
      have hprep : ∃ (buf1 : LookaheadBuf T k) (eof1 : Bool) (rem1 : List T),
          (buf1.1.length = k ∨ eof1 = true) ∧ (eof1 = true → rem1 = []) ∧ buf1.1 ++ rem1 = t :: (us ++ v) ∧
          PDADerives (llkPredPDA G k)
            ⟨.run buf eof, if eof then [] else endMarkerEncode rem,
              annotateLLStack G k (.tm t :: (ofTerminals us ++ β)) htβ⟩
            ⟨.run buf1 eof1, if eof1 then [] else endMarkerEncode rem1,
              annotateLLStack G k (.tm t :: (ofTerminals us ++ β)) htβ⟩ := by
        cases eof with
        | true => exact ⟨buf, true, rem, Or.inr rfl, heof, by simpa [List.cons_append] using hEq, .refl⟩
        | false =>
            have hstk : annotateLLStack G k (.tm t :: (ofTerminals us ++ β)) htβ =
                some (⟨.tm t, htβ (.tm t) (by simp)⟩, foldFirstK G k (ofTerminals us ++ β) (firstKSet G k [])) ::
                  annotateLLStack G k (ofTerminals us ++ β) husβ := by simp [annotateLLStack, annotateLLPush]
            rw [hstk]; rcases llkPredPDA_fillBuf G k _ _ rem buf with ⟨b1, e1, r1, hfull, happ, he1, d1⟩
            exact ⟨b1, e1, r1, hfull, he1, by rw [happ, hEq]; rfl, by simpa using d1⟩
      rcases hprep with ⟨buf1, eof1, rem1, hfull, he1, happ, d1⟩
      have hne_buf : buf1.1 ≠ [] := fun hnil => by
        rcases hfull with hlen | he
        · rw [hnil] at hlen; simp at hlen; omega
        · rw [hnil, he1 he] at happ; simp at happ
      cases hb1 : buf1.1 with
      | nil => exact absurd hb1 hne_buf
      | cons t' brest =>
          rw [hb1, List.cons_append, List.cons.injEq] at happ; obtain ⟨rfl, happ'⟩ := happ
          have hnotcond : ¬ (buf1.1.length < k ∧ eof1 = false) := by
            rintro ⟨hlt, hf⟩; rcases hfull with hlen | he
            · omega
            · rw [hf] at he; cases he
          let buf2 : LookaheadBuf T k := ⟨brest, by have := buf1.2; rw [hb1] at this; simp at this; omega⟩
          have hpop : llkPopBuf buf1 t' = some buf2 := llkPopBuf_cons_eq hb1
          have hstep : PDAStep (llkPredPDA G k)
              ⟨.run buf1 eof1, if eof1 then [] else endMarkerEncode rem1,
                annotateLLStack G k (.tm t' :: (ofTerminals us ++ β)) htβ⟩
              ⟨.run buf2 eof1, if eof1 then [] else endMarkerEncode rem1,
                annotateLLStack G k (ofTerminals us ++ β) husβ⟩ := by
            have hstk : annotateLLStack G k (.tm t' :: (ofTerminals us ++ β)) htβ =
                some (⟨.tm t', htβ (.tm t') (by simp)⟩, foldFirstK G k (ofTerminals us ++ β) (firstKSet G k [])) ::
                  annotateLLStack G k (ofTerminals us ++ β) husβ := by simp [annotateLLStack, annotateLLPush]
            rw [hstk]
            simpa using (PDAStep.epsilon (M := llkPredPDA G k) (q := .run buf1 eof1) (q' := .run buf2 eof1)
              (w := if eof1 then [] else endMarkerEncode rem1)
              (γ := some (⟨.tm t', htβ (.tm t') (by simp)⟩, foldFirstK G k (ofTerminals us ++ β) (firstKSet G k [])))
              (s := annotateLLStack G k (ofTerminals us ++ β) husβ) (pushed := [])
              (by simp only [llkPredPDA, hnotcond, ↓reduceIte, hpop, Finset.mem_singleton]))
          rcases ih β husβ hβ buf2 eof1 rem1 he1 v happ' with ⟨buf', eof', rem', he', hv, d2⟩
          exact ⟨buf', eof', rem', he', hv, d1.trans (.head hstep d2)⟩

private theorem leftmostDeriv_mem_usedSyms {N T : Type} [DecidableEq N] [DecidableEq T]
    {G : LRGrammar N T} {s : List (Sym N T)} (hd : LeftmostDeriv G [.nt G.start] s) :
    ∀ X ∈ s, X ∈ usedSyms G := by
  induction hd with
  | refl => intro X hX; simp at hX; subst hX; exact mem_usedSyms_start G
  | tail _ hst ih =>
      rcases hst with ⟨pre, p, suf, hp, heq, rfl⟩
      intro X hX; simp only [List.mem_append] at hX
      rcases hX with (h1 | h2) | h3
      · exact ih X (by rw [heq]; simp [h1])
      · exact mem_usedSyms_rhs hp h2
      · exact ih X (by rw [heq]; simp [h3])

private theorem llkPredPDA_complete {N T : Type} [Fintype T] [DecidableEq N] [DecidableEq T]
    (G : LRGrammar N T) (k : ℕ) (hk : 1 ≤ k) (hLL : IsLLk G k) :
    ∀ {s : List (Sym N T)} {w : List T}, LeftmostDeriv G s (ofTerminals w) →
      ∀ (pref : List T) (β : List (Sym N T)) (hβ : ∀ X ∈ β, X ∈ usedSyms G)
        (buf : LookaheadBuf T k) (eof : Bool) (rem : List T),
        s = ofTerminals pref ++ β → LeftmostDeriv G [.nt G.start] (ofTerminals pref ++ β) →
        (eof = true → rem = []) → ∀ v : List T, w = pref ++ v → buf.1 ++ rem = v →
        PDADerives (llkPredPDA G k)
          ⟨.run buf eof, if eof then [] else endMarkerEncode rem, annotateLLStack G k β hβ⟩ ⟨.done, [], []⟩ := by
  intro s w hd; induction hd using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro pref β hβ buf eof rem hs _ heof v hw hbr
      have hβeq : β = ofTerminals v := by rw [hw, ofTerminals_append] at hs; exact (List.append_cancel_left hs).symm
      subst hβeq
      have hnilβ : ∀ X ∈ ([] : List (Sym N T)), X ∈ usedSyms G := fun _ h => by cases h
      rcases llkPredPDA_consumeTerminals G k hk v [] (by simpa using hβ) hnilβ buf eof rem heof []
        (by simpa using hbr) with ⟨buf1, eof1, rem1, he1, hnil, d1⟩
      obtain ⟨hb1, hr1⟩ := List.append_eq_nil_iff.mp hnil
      have d1' : PDADerives (llkPredPDA G k)
          ⟨.run buf eof, if eof then [] else endMarkerEncode rem, annotateLLStack G k (ofTerminals v) hβ⟩
          ⟨.run buf1 eof1, if eof1 then [] else endMarkerEncode rem1, annotateLLStack G k [] hnilβ⟩ := by
        simpa using d1
      have dfin : PDADerives (llkPredPDA G k)
          ⟨.run buf1 eof1, if eof1 then [] else endMarkerEncode rem1, annotateLLStack G k [] hnilβ⟩
          ⟨.done, [], []⟩ := by
        cases eof1 with
        | true =>
            exact .single (by simpa [annotateLLStack, annotateLLPush] using (PDAStep.epsilon (M := llkPredPDA G k)
              (q := .run buf1 true) (q' := .done) (w := []) (γ := none) (s := []) (pushed := [])
              (by simp [llkPredPDA, hb1])))
        | false =>
            rw [hr1]; have hlt : buf1.1.length < k := by rw [hb1]; simp; omega
            have h1 : PDAStep (llkPredPDA G k) ⟨.run buf1 false, endMarkerEncode [], annotateLLStack G k [] hnilβ⟩
                ⟨.run buf1 true, [], annotateLLStack G k [] hnilβ⟩ := by
              simpa [endMarkerEncode, annotateLLStack, annotateLLPush] using
                (PDAStep.consume (M := llkPredPDA G k) (q := .run buf1 false) (q' := .run buf1 true)
                  (a := .inr ()) (w := []) (γ := none) (s := []) (pushed := [none]) (by simp [llkPredPDA, hlt]))
            have h2 : PDAStep (llkPredPDA G k) ⟨.run buf1 true, [], annotateLLStack G k [] hnilβ⟩ ⟨.done, [], []⟩ := by
              simpa [annotateLLStack, annotateLLPush] using (PDAStep.epsilon (M := llkPredPDA G k)
                (q := .run buf1 true) (q' := .done) (w := []) (γ := none) (s := []) (pushed := [])
                (by simp [llkPredPDA, hb1]))
            exact .head h1 (.single h2)
      exact d1'.trans dfin
  | head hst hrest ih =>
      intro pref β hβ buf eof rem hs hreach heof v hw hbr
      rcases hst with ⟨pre, p, suf, hp, heq, rfl⟩
      have hge : pref.length ≤ pre.length := by
        by_contra hlt; push Not at hlt
        have hmem : Sym.nt p.lhs ∈ ofTerminals (N := N) pref := by
          have hg := congrArg (·[pre.length]?) (hs.symm.trans heq)
          rw [List.getElem?_append_left (by rw [ofTerminals_length]; exact hlt), List.append_assoc,
            List.getElem?_append_right (by rw [ofTerminals_length]), ofTerminals_length, Nat.sub_self] at hg
          exact List.mem_of_getElem? (by simpa using hg)
        exact not_nt_mem_ofTerminals p.lhs pref hmem
      have hpre_eq : pre = pref ++ pre.drop pref.length := by
        have htk := congrArg (List.take pref.length) (hs.symm.trans heq)
        rw [List.take_left' (ofTerminals_length pref), List.append_assoc,
          List.take_append_of_le_length (by rw [ofTerminals_length]; exact hge)] at htk
        have hpf : pref = pre.take pref.length :=
          ofTerminals_injective (by simpa [ofTerminals, List.map_take] using htk)
        conv_lhs => rw [← List.take_append_drop pref.length pre, ← hpf]
      have hβeq : β = ofTerminals (pre.drop pref.length) ++ ([.nt p.lhs] ++ suf) := by
        have heq' := hs.symm.trans heq
        rw [hpre_eq, ofTerminals_append, List.append_assoc, List.append_assoc] at heq'
        exact List.append_cancel_left heq'
      rcases (leftmostDeriv_split_append (ofTerminals pre) (p.rhs ++ suf) w).mp
        (by simpa [List.append_assoc] using hrest) with ⟨w1, v0, hw0, d1', hd_prhs⟩
      have hw1 : w1 = pre := ofTerminals_injective (leftmostDeriv_ofTerminals_eq d1')
      rw [hw1] at hw0
      have hv_eq : v = pre.drop pref.length ++ v0 :=
        List.append_cancel_left (by
          calc pref ++ v = w := hw.symm
            _ = pre ++ v0 := hw0
            _ = pref ++ (pre.drop pref.length ++ v0) := by
                conv_lhs => rw [hpre_eq]
                simp only [List.append_assoc])
      have hβ' : ∀ X ∈ ofTerminals (pre.drop pref.length) ++ ([.nt p.lhs] ++ suf), X ∈ usedSyms G :=
        hβeq ▸ hβ
      have hAsuf : ∀ X ∈ [.nt p.lhs] ++ suf, X ∈ usedSyms G :=
        fun X hX => hβ' X (List.mem_append_right _ hX)
      have hsuf : ∀ X ∈ suf, X ∈ usedSyms G := fun X hX => hAsuf X (by simp [hX])
      have hprhs : ∀ X ∈ p.rhs, X ∈ usedSyms G := fun X hX => mem_usedSyms_rhs hp hX
      have hnextβ : ∀ X ∈ p.rhs ++ suf, X ∈ usedSyms G := fun X hX => by
        rcases List.mem_append.mp hX with h1 | h2; exact hprhs X h1; exact hsuf X h2
      have d1_raw := llkPredPDA_consumeTerminals G k hk (pre.drop pref.length) ([.nt p.lhs] ++ suf)
        hβ' hAsuf buf eof rem heof v0 (hbr.trans hv_eq)
      rcases d1_raw with ⟨buf1, eof1, rem1, he1, hv0, d1⟩
      have hfill : ∃ (buf2 : LookaheadBuf T k) (eof2 : Bool) (rem2 : List T),
          (buf2.1.length = k ∨ eof2 = true) ∧ (eof2 = true → rem2 = []) ∧ buf2.1 ++ rem2 = v0 ∧
          PDADerives (llkPredPDA G k)
            ⟨.run buf1 eof1, if eof1 then [] else endMarkerEncode rem1,
              annotateLLStack G k ([.nt p.lhs] ++ suf) hAsuf⟩
            ⟨.run buf2 eof2, if eof2 then [] else endMarkerEncode rem2,
              annotateLLStack G k ([.nt p.lhs] ++ suf) hAsuf⟩ := by
        cases eof1 with
        | true => exact ⟨buf1, true, rem1, Or.inr rfl, he1, hv0, .refl⟩
        | false =>
            have hstk : annotateLLStack G k ([.nt p.lhs] ++ suf) hAsuf =
                some (⟨.nt p.lhs, hAsuf (.nt p.lhs) (by simp)⟩, foldFirstK G k suf (firstKSet G k [])) ::
                  annotateLLStack G k suf hsuf := by simp [annotateLLStack, annotateLLPush]
            rw [hstk]; rcases llkPredPDA_fillBuf G k _ _ rem1 buf1 with ⟨b2, e2, r2, hfull, happ, he2, d2⟩
            exact ⟨b2, e2, r2, hfull, he2, happ.trans hv0, by simpa using d2⟩
      rcases hfill with ⟨buf2, eof2, rem2, hfull, he2, hv0', d2⟩
      have hbuf2_eq : buf2.1 = firstK k v0 := by
        rw [← hv0', firstK]; rcases hfull with hlen | he
        · rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
        · rw [he2 he, List.append_nil, List.take_of_length_le buf2.2]
      have hft : foldFirstK G k suf (firstKSet G k []) = firstKSet G k suf := by rw [foldFirstK_eq, List.append_nil]
      have hreach' : LeftmostDeriv G [.nt G.start] (ofTerminals pre ++ [.nt p.lhs] ++ suf) := by
        rw [hβeq] at hreach
        have hrew : ofTerminals pref ++ (ofTerminals (pre.drop pref.length) ++ ([.nt p.lhs] ++ suf)) =
            ofTerminals pre ++ [.nt p.lhs] ++ suf := by
          conv_rhs => rw [hpre_eq, ofTerminals_append]
          simp only [List.append_assoc]
        exact hrew ▸ hreach
      have hS_eq : llkCandidates G k p.lhs (foldFirstK G k suf (firstKSet G k [])) buf2 = {p} := by
        rw [hft]; ext q; simp only [Finset.mem_singleton, llkCandidates, Finset.mem_filter, List.mem_toFinset]
        constructor
        · rintro ⟨hqG, hqLhs, hqMem⟩
          rw [← firstKSet_append G k q.rhs suf] at hqMem
          simp only [firstKSet, Finset.mem_filter, Finset.mem_univ, true_and] at hqMem
          rcases hqMem with ⟨vq, hdq, hfkq⟩
          have hd1 : LeftmostDeriv G (ofTerminals pre ++ p.rhs ++ suf) (ofTerminals (pre ++ v0)) := by
            rw [ofTerminals_append, List.append_assoc]; exact leftmostDeriv_ofTerminals_append pre hd_prhs
          have hd2 : LeftmostDeriv G (ofTerminals pre ++ q.rhs ++ suf) (ofTerminals (pre ++ vq)) := by
            rw [ofTerminals_append, List.append_assoc]; exact leftmostDeriv_ofTerminals_append pre hdq
          exact (hLL pre v0 vq p.lhs suf p q hreach' hp rfl hd1 hqG hqLhs hd2
            (hbuf2_eq.symm.trans hfkq.symm)).symm
        · intro hq; rw [hq]; refine ⟨hp, rfl, ?_⟩
          rw [← firstKSet_append G k p.rhs suf]; simp only [firstKSet, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨v0, hd_prhs, hbuf2_eq.symm⟩
      have hnotcond : ¬ (buf2.1.length < k ∧ eof2 = false) := by
        rintro ⟨hlt, hf⟩; rcases hfull with hlen | he
        · omega
        · rw [hf] at he; cases he
      have hstep : PDAStep (llkPredPDA G k)
          ⟨.run buf2 eof2, if eof2 then [] else endMarkerEncode rem2,
            annotateLLStack G k ([.nt p.lhs] ++ suf) hAsuf⟩
          ⟨.run buf2 eof2, if eof2 then [] else endMarkerEncode rem2,
            annotateLLStack G k (p.rhs ++ suf) hnextβ⟩ := by
        have hstk1 : annotateLLStack G k ([.nt p.lhs] ++ suf) hAsuf =
            some (⟨.nt p.lhs, hAsuf (.nt p.lhs) (by simp)⟩, foldFirstK G k suf (firstKSet G k [])) ::
              annotateLLStack G k suf hsuf := by simp [annotateLLStack, annotateLLPush]
        have hstk2 : annotateLLPush G k p.rhs hprhs (foldFirstK G k suf (firstKSet G k [])) ++
            annotateLLStack G k suf hsuf = annotateLLStack G k (p.rhs ++ suf) hnextβ := by
          rw [hft]; exact annotateLLPush_append G k p.rhs suf hprhs hsuf
        rw [hstk1, ← hstk2]
        have hexp := llkExpandNT_eq_singleton G k buf2 eof2 p.lhs
          (foldFirstK G k suf (firstKSet G k [])) hp hS_eq
        exact .epsilon (by simp only [llkPredPDA, hnotcond, ↓reduceIte, hexp, Finset.mem_singleton])
      have hreach_next : LeftmostDeriv G [.nt G.start] (ofTerminals pre ++ (p.rhs ++ suf)) :=
        hreach'.tail ⟨pre, p, suf, hp, rfl, by simp [List.append_assoc]⟩
      have d1'' : PDADerives (llkPredPDA G k)
          ⟨.run buf eof, if eof then [] else endMarkerEncode rem, annotateLLStack G k β hβ⟩
          ⟨.run buf1 eof1, if eof1 then [] else endMarkerEncode rem1,
            annotateLLStack G k ([.nt p.lhs] ++ suf) hAsuf⟩ := by
        subst hβeq; exact d1
      exact d1''.trans (d2.trans (.head hstep (ih pre (p.rhs ++ suf) hnextβ buf2 eof2 rem2
        (by simp [List.append_assoc]) hreach_next he2 v0 hw0 hv0')))

/-- **Every `LL(k)` language is `IsDeterministicContextFree` (`llk_subset_atlasDCFL`):**
Constructive compilation of any `LL(k)` grammar into a deterministic top-down `FIRST_k`-annotated
predictive PDA, with no productivity or non-emptiness assumptions. -/
theorem llk_subset_atlasDCFL {T : Type} [Fintype T] [DecidableEq T] {k : ℕ}
    {L : Language T} (hL : IsLLkLanguage k L) : IsDeterministicContextFree L := by
  classical
  rcases hL with ⟨N, _, G, hLL, rfl⟩
  let k' : ℕ := max k 1
  have hk' : 1 ≤ k' := le_max_right k 1
  have hLL' : IsLLk G k' := llk_of_le (le_max_left k 1) hLL
  have hS : ∀ X ∈ ([Sym.nt G.start] : List (Sym N T)), X ∈ usedSyms G := fun X hX => by
    simp at hX; subst hX; exact mem_usedSyms_start G
  refine ⟨LLState T k', Option (UsedSym G × Finset (LookaheadBuf T k')), inferInstance, inferInstance,
    llkPredPDA G k', llkPredPDA_det G k',
    ⟨Finset.univ, fun _ _ _ hx => False.elim (hx (Finset.mem_univ _))⟩, ?_⟩
  ext z; change z ∈ (llkPredPDA G k').accepts ↔ z ∈ (fun w : List T => endMarkerEncode w) '' language G
  constructor
  · rintro ⟨qf, hder⟩
    rcases (pdaDerives_iff_exists_n (llkPredPDA G k')).mp hder with ⟨n, hn⟩
    cases n with
    | zero => cases hn
    | succ m => cases hn with | succ h1 hrem => cases h1 with
      | consume hm => simp [llkPredPDA] at hm
      | epsilon hm =>
          dsimp only [llkPredPDA] at hm; obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
          rcases (llkPredPDA_sound G k' m ⟨[], Nat.zero_le k'⟩ false z [.nt G.start] hS qf
            (by simpa using hrem)).1 rfl with ⟨w, rfl, hd⟩
          exact ⟨w, leftmostDeriv_to_rightmostDeriv (by simpa using hd), rfl⟩
  · rintro ⟨w, hw, rfl⟩
    have hlm : LeftmostDeriv G [.nt G.start] (ofTerminals w) := rightmostDeriv_to_leftmostDeriv hw
    have hinit : PDAStep (llkPredPDA G k') ⟨.init, endMarkerEncode w, [none]⟩
        ⟨.run ⟨[], Nat.zero_le k'⟩ false, endMarkerEncode w, annotateLLStack G k' [.nt G.start] hS⟩ := by
      simpa using (PDAStep.epsilon (M := llkPredPDA G k') (q := .init) (q' := .run ⟨[], Nat.zero_le k'⟩ false)
        (w := endMarkerEncode w) (γ := none) (s := []) (pushed := annotateLLStack G k' [.nt G.start] hS)
        (by simp [llkPredPDA]))
    have drun := llkPredPDA_complete G k' hk' hLL' hlm [] [.nt G.start] hS ⟨[], Nat.zero_le k'⟩ false w
      rfl .refl (fun h => (by cases h)) w rfl rfl
    exact ⟨.done, .head hinit (by simpa using drun)⟩

/-- **Rosenkrantz–Stearns–Knuth Inclusion (`LL(k) ⊆ LR(1) = DCFL`):**
Every `LL(k)` language belongs to `IsDeterministicContextFree`, `Knuth65.IsDCFL`, `IsLR1Language`,
and `IsLRkLanguage j` for every `j ≥ 1`. -/
theorem llk_subset_lrk_and_dcfl {T : Type} [Fintype T] [DecidableEq T] {k : ℕ}
    {L : Language T} (hL : IsLLkLanguage k L) :
    IsDeterministicContextFree L ∧ IsDCFL L ∧ IsLR1Language L ∧ (∀ j, 1 ≤ j → IsLRkLanguage j L) := by
  have hAtlas : IsDeterministicContextFree L := llk_subset_atlasDCFL hL
  have hKnuth : IsDCFL L := atlasDCFL_subset_knuthDCFL hAtlas
  have hLR1 : IsLR1Language L := knuth65_lr1_eq_dcfl.mpr hKnuth
  exact ⟨hAtlas, hKnuth, hLR1, fun j hj => (knuth65_lrk_collapse hj).mpr hLR1⟩

end LLkToDCFL


/-! ## Section 2: Stearns (1967) & Valiant (1975) Regularity, Succinctness, & One-Counter DPDA -/

section StearnsValiantRegularityAndOneCounter

open PNP.SenizerguesStirlingJancarDPDAEquivCore
  (DetFOG dpdaToDetFOG dpda_equiv_iff_detFOG_equiv detFOG_equiv_decidable_of_cutoff
   detFOGAcceptsBool EqLv ListEnum tower primrec₂_tower)

/-- Valiant (1975) doubly-exponential DFA state bound `2^(2^(q*(g+1)+1))` for regular DPDAs
(`doi:10.1145/321864.321865`, improving Stearns 1967 `doi:10.1016/s0019-9958(67)90591-8`). -/
def valiant75Bound (q g : ℕ) : ℕ := 2 ^ (2 ^ (q * (g + 1) + 1))

/-- The Stearns–Valiant doubly-exponential bound `valiant75Bound` is primitive recursive. -/
theorem primrec₂_valiant75Bound : Primrec₂ valiant75Bound := by
  have h1 : Primrec₂ (fun q g : ℕ => q * (g + 1) + 1) :=
    Primrec.succ.comp₂ (Primrec.nat_mul.comp₂ Primrec₂.left (Primrec.succ.comp₂ Primrec₂.right))
  have h2 : Primrec₂ (fun q g : ℕ => tower 2 (q * (g + 1) + 1)) :=
    primrec₂_tower.comp (Primrec₂.const 2) h1
  exact h2.of_eq fun _ _ => rfl

/-- Concrete small-parameter values of `valiant75Bound` (`256` and `65536`). -/
theorem valiant75Bound_concrete : valiant75Bound 1 1 = 256 ∧ valiant75Bound 1 2 = 65536 :=
  ⟨rfl, rfl⟩

/-- Stack bounded in length by `B`. -/
abbrev BStack (Γ : Type) (B : ℕ) := { s : List Γ // s.length ≤ B }

-- `Fintype` instance for bounded-height stacks `BStack Γ B`.
noncomputable instance instFintypeBStack {Γ : Type} [Fintype Γ] (B : ℕ) : Fintype (BStack Γ B) :=
  Fintype.ofInjective (fun s : BStack Γ B => fun i : Fin B => s.1[i.1]?) fun ⟨a, ha⟩ ⟨b, hb⟩ h => by
    apply Subtype.ext; apply List.ext_getElem?; intro i
    by_cases hi : i < B
    · exact congrFun h ⟨i, hi⟩
    · rw [List.getElem?_eq_none (le_trans ha (Nat.le_of_not_lt hi)),
          List.getElem?_eq_none (le_trans hb (Nat.le_of_not_lt hi))]

/-- Derivation of a `PDA` whose every intermediate stack has length at most `B`. -/
inductive PDADerivesBounded {α σ Γ : Type} (M : PDA α σ Γ) (B : ℕ) :
    PDAConfig α σ Γ → PDAConfig α σ Γ → Prop where
  | refl (c : PDAConfig α σ Γ) (h : c.stack.length ≤ B) : PDADerivesBounded M B c c
  | head {c₁ c₂ c₃ : PDAConfig α σ Γ} (h₁ : c₁.stack.length ≤ B) (hst : PDAStep M c₁ c₂)
      (hrest : PDADerivesBounded M B c₂ c₃) : PDADerivesBounded M B c₁ c₃

/-- A `PDA` is stack-height-bounded by `B` if every accepting run stays within stack height `B`. -/
def StackHeightBounded {α σ Γ : Type} (M : PDA α σ Γ) (B : ℕ) : Prop :=
  ∀ w qf, PDADerives M ⟨M.start, w, [M.startStack]⟩ ⟨qf, [], []⟩ →
    PDADerivesBounded M B ⟨M.start, w, [M.startStack]⟩ ⟨qf, [], []⟩

/-- Single bounded `ε`-step on `(state, bounded stack)`. -/
noncomputable def epsStepB {α σ Γ : Type} (M : PDA α σ Γ) (B : ℕ)
    (bs : σ × BStack Γ B) : Option (σ × BStack Γ B) :=
  match bs.2.1 with
  | [] => none
  | γ :: rest =>
      letI := Classical.propDecidable
      if h : (M.step bs.1 none γ).Nonempty then
        if hlen : (h.choose.2 ++ rest).length ≤ B then some (h.choose.1, ⟨h.choose.2 ++ rest, hlen⟩)
        else none
      else none

/-- Iterate bounded `ε`-steps up to `fuel` steps until a non-`ε` configuration is reached. -/
noncomputable def epsCloseB {α σ Γ : Type} (M : PDA α σ Γ) (B : ℕ) :
    ℕ → σ × BStack Γ B → Option (σ × BStack Γ B)
  | 0, bs => if (epsStepB M B bs).isNone then some bs else none
  | fuel + 1, bs => match epsStepB M B bs with
      | none => some bs
      | some bs' => epsCloseB M B fuel bs'

/-- Close bounded `ε`-steps and consume one token `a : T ⊕ Unit`. -/
noncomputable def stepTokB {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA (T ⊕ Unit) σ Γ) (B : ℕ) (bs : σ × BStack Γ B) (a : T ⊕ Unit) :
    Option (σ × BStack Γ B) :=
  match epsCloseB M B (Fintype.card (σ × BStack Γ B)) bs with
  | none => none
  | some (q, s) => match s.1 with
      | [] => none
      | γ :: rest =>
          letI := Classical.propDecidable
          if h : (M.step q (some a) γ).Nonempty then
            if hlen : (h.choose.2 ++ rest).length ≤ B then
              some (h.choose.1, ⟨h.choose.2 ++ rest, hlen⟩)
            else none
          else none

/-- Constructive stack-height-bounded DPDA-to-DFA compiler (Stearns 1967 / Valiant 1975). -/
noncomputable def dpdaBoundedToDFA {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA (T ⊕ Unit) σ Γ) (B : ℕ) : DFA T (Option (σ × BStack Γ B)) where
  start := if h : 1 ≤ B then some (M.start, ⟨[M.startStack], h⟩) else none
  step st a := st.bind fun bs => stepTokB M B bs (.inl a)
  accept := { st | ∃ bs bs' qf, st = some bs ∧ stepTokB M B bs (.inr ()) = some bs' ∧
    epsCloseB M B (Fintype.card (σ × BStack Γ B)) bs' = some (qf, ⟨[], Nat.zero_le B⟩) }

private theorem epsStepB_sound {α σ Γ : Type} (M : PDA α σ Γ) (B : ℕ)
    {bs bs' : σ × BStack Γ B} (h : epsStepB M B bs = some bs') (w : List α) :
    PDAStep M ⟨bs.1, w, bs.2.1⟩ ⟨bs'.1, w, bs'.2.1⟩ := by
  classical
  rcases bs with ⟨q, ⟨s, hs⟩⟩; unfold epsStepB at h; dsimp only at h
  cases s with
  | nil => cases h
  | cons γ rest =>
      dsimp only at h; split_ifs at h with hne hlen
      cases h; exact .epsilon hne.choose_spec

private theorem epsCloseB_sound {α σ Γ : Type} (M : PDA α σ Γ) (B : ℕ) :
    ∀ (fuel : ℕ) {bs bs' : σ × BStack Γ B}, epsCloseB M B fuel bs = some bs' →
      ∀ w : List α, PDADerives M ⟨bs.1, w, bs.2.1⟩ ⟨bs'.1, w, bs'.2.1⟩
  | 0, bs, bs', h, w => by
      unfold epsCloseB at h; split_ifs at h
      cases h; exact .refl
  | fuel + 1, bs, bs', h, w => by
      unfold epsCloseB at h
      cases hs : epsStepB M B bs with
      | none => rw [hs] at h; cases h; exact .refl
      | some bs1 =>
          rw [hs] at h
          exact .head (epsStepB_sound M B hs w) (epsCloseB_sound M B fuel h w)

private theorem stepTokB_sound {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA (T ⊕ Unit) σ Γ) (B : ℕ) {bs bs' : σ × BStack Γ B} {a : T ⊕ Unit}
    (h : stepTokB M B bs a = some bs') (w : List (T ⊕ Unit)) :
    PDADerives M ⟨bs.1, a :: w, bs.2.1⟩ ⟨bs'.1, w, bs'.2.1⟩ := by
  classical
  unfold stepTokB at h
  cases hc : epsCloseB M B (Fintype.card (σ × BStack Γ B)) bs with
  | none => rw [hc] at h; cases h
  | some bs1 =>
      rw [hc] at h; rcases bs1 with ⟨q1, ⟨s1, hs1⟩⟩; dsimp only at h
      cases s1 with
      | nil => cases h
      | cons γ rest =>
          dsimp only at h; split_ifs at h with hne hlen
          cases h
          exact (epsCloseB_sound M B _ hc (a :: w)).trans (.single (.consume hne.choose_spec))

private theorem dpdaBoundedToDFA_evalFrom_sound {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA (T ⊕ Unit) σ Γ) (B : ℕ) :
    ∀ (w : List T) (bs bs' : σ × BStack Γ B),
      (dpdaBoundedToDFA M B).evalFrom (some bs) w = some bs' →
      ∀ rem : List (T ⊕ Unit), PDADerives M ⟨bs.1, w.map Sum.inl ++ rem, bs.2.1⟩ ⟨bs'.1, rem, bs'.2.1⟩
  | [], bs, bs', h, rem => by simp [DFA.evalFrom] at h; subst h; exact .refl
  | a :: ws, bs, bs', h, rem => by
      simp only [DFA.evalFrom, List.foldl_cons, dpdaBoundedToDFA, Option.bind_some] at h
      cases hs : stepTokB M B bs (.inl a) with
      | none =>
          rw [hs] at h
          have hnone : ∀ l : List T,
              List.foldl (fun st x => st.bind fun b => stepTokB M B b (.inl x)) none l = none := by
            intro l; induction l with | nil => rfl | cons _ _ ih => simpa using ih
          rw [hnone] at h; cases h
      | some bs1 =>
          rw [hs] at h
          exact (stepTokB_sound M B hs (ws.map Sum.inl ++ rem)).trans
            (dpdaBoundedToDFA_evalFrom_sound M B ws bs1 bs' h rem)

private theorem pdaDerivesN_eps_no_repeat {α σ Γ : Type} {M : PDA α σ Γ}
    (hdet : M.IsDeterministic) {n k : ℕ} {q qf : σ} {w : List α} {s : List Γ}
    (hacc : PDADerivesN M n ⟨q, w, s⟩ ⟨qf, [], []⟩) (hkpos : 0 < k)
    (hloop : PDADerivesN M k ⟨q, w, s⟩ ⟨q, w, s⟩) : False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases hle : k ≤ n
      · have hsub := pdaDerivesN_det_sub hdet hloop hacc hle
        exact ih (n - k) (by omega) hsub
      · have hsub := pdaDerivesN_det_sub hdet hacc hloop (by omega)
        cases hkn : k - n with
        | zero => omega
        | succ d => rw [hkn] at hsub; cases hsub with | succ hs _ => exact not_pdaStep_nil_stack hs

private theorem epsCloseB_of_eps_chain {α σ Γ : Type} [Fintype σ] [Fintype Γ]
    {M : PDA α σ Γ} (hdet : M.IsDeterministic) (B : ℕ) :
    ∀ {m n : ℕ} {w : List α} {qf : σ} (bs bs_end : σ × BStack Γ B),
      (∀ t, t < m → ∃ bs1 bs2 : σ × BStack Γ B, epsStepB M B bs1 = some bs2) →
      ∀ (f : Fin (m + 1) → σ × BStack Γ B),
        f ⟨0, Nat.zero_lt_succ m⟩ = bs → f ⟨m, Nat.lt_succ_self m⟩ = bs_end →
        (∀ i : Fin m, epsStepB M B (f ⟨i.1, by omega⟩) = some (f ⟨i.1 + 1, by omega⟩)) →
        epsStepB M B bs_end = none →
        PDADerivesN M n ⟨bs.1, w, bs.2.1⟩ ⟨qf, [], []⟩ →
        epsCloseB M B (Fintype.card (σ × BStack Γ B)) bs = some bs_end := by
  intro m n w qf bs bs_end _ f h0 hm hstep hstop hacc
  have hreach : ∀ i : Fin (m + 1), PDADerivesN M i.1 ⟨bs.1, w, bs.2.1⟩ ⟨(f i).1, w, (f i).2.1⟩ := by
    intro ⟨i, hi⟩; induction i with
    | zero => rw [h0]; exact .zero _
    | succ j ih =>
        have hst := epsStepB_sound M B (hstep ⟨j, by omega⟩) w
        have h1 := ih (by omega)
        exact pdaDerivesN_trans h1 (.succ hst (.zero _))
  have hstep_sub : ∀ (i j : Fin (m + 1)), i.1 ≤ j.1 →
      PDADerivesN M (j.1 - i.1) ⟨(f i).1, w, (f i).2.1⟩ ⟨(f j).1, w, (f j).2.1⟩ := by
    intro i j hij
    exact pdaDerivesN_det_sub hdet (hreach i) (hreach j) hij
  have hinj : Function.Injective f := by
    intro i j hij; by_contra hne
    have hlt_or : i.1 < j.1 ∨ j.1 < i.1 := Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h))
    rcases hlt_or with hlt | hlt
    · have hloop := hstep_sub i j (le_of_lt hlt)
      rw [hij] at hloop
      obtain ⟨_, hrem⟩ := pdaDerivesN_det_split_to_empty hdet (hreach j) hacc
      exact pdaDerivesN_eps_no_repeat hdet hrem (by omega) hloop
    · have hloop := hstep_sub j i (le_of_lt hlt)
      rw [← hij] at hloop
      obtain ⟨_, hrem⟩ := pdaDerivesN_det_split_to_empty hdet (hreach i) hacc
      exact pdaDerivesN_eps_no_repeat hdet hrem (Nat.sub_pos_of_lt hlt) hloop
  have hcard : m + 1 ≤ Fintype.card (σ × BStack Γ B) := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj
  have haux : ∀ (d k : ℕ) (hk : k ≤ m) (fuel : ℕ), d = m - k → d ≤ fuel →
      epsCloseB M B fuel (f ⟨k, by omega⟩) = some bs_end := by
    intro d; induction d with
    | zero =>
        intro k hk fuel hd _
        have hkm : k = m := by omega
        subst hkm; rw [hm]
        cases fuel with
        | zero => simp [epsCloseB, hstop]
        | succ _ => simp [epsCloseB, hstop]
    | succ d' ih =>
        intro k hk fuel hd hfuel
        cases fuel with
        | zero => omega
        | succ fuel' =>
            simp only [epsCloseB, hstep ⟨k, by omega⟩]
            exact ih (k + 1) (by omega) fuel' (by omega) (by omega)
  rw [← h0]; exact haux m 0 (Nat.zero_le m) (Fintype.card (σ × BStack Γ B)) (by omega) (by omega)

private theorem pdaDerivesBounded_to_n {α σ Γ : Type} {M : PDA α σ Γ} {B : ℕ}
    {c₁ c₂ : PDAConfig α σ Γ} (h : PDADerivesBounded M B c₁ c₂) :
    ∃ n, PDADerivesN M n c₁ c₂ := by
  induction h with
  | refl _ _ => exact ⟨0, .zero _⟩
  | head _ hst _ ih => rcases ih with ⟨n, hn⟩; exact ⟨n + 1, .succ hst hn⟩

private theorem dpdaBoundedToDFA_complete {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    {M : PDA (T ⊕ Unit) σ Γ} (hdet : M.IsDeterministic) (B : ℕ) :
    ∀ (u : List T) (bs : σ × BStack Γ B) (qf : σ),
      PDADerivesBounded M B ⟨bs.1, endMarkerEncode u, bs.2.1⟩ ⟨qf, [], []⟩ →
      (dpdaBoundedToDFA M B).evalFrom (some bs) u ∈ (dpdaBoundedToDFA M B).accept := by
  have heps_chain : ∀ {w : List (T ⊕ Unit)} {bs : σ × BStack Γ B} {qf : σ},
      PDADerivesBounded M B ⟨bs.1, w, bs.2.1⟩ ⟨qf, [], []⟩ →
      ∃ (bs1 : σ × BStack Γ B),
        epsCloseB M B (Fintype.card (σ × BStack Γ B)) bs = some bs1 ∧
        (w = [] ∧ bs1 = (qf, ⟨[], Nat.zero_le B⟩) ∨
         ∃ a ws bs2, w = a :: ws ∧ stepTokB M B bs a = some bs2 ∧
           PDADerivesBounded M B ⟨bs2.1, ws, bs2.2.1⟩ ⟨qf, [], []⟩) := by
    intro w bs qf hbd
    have hbuild : ∀ {c₁ c₂ : PDAConfig (T ⊕ Unit) σ Γ}, PDADerivesBounded M B c₁ c₂ →
        c₂ = ⟨qf, [], []⟩ →
        ∀ (h1 : c₁.stack.length ≤ B),
          ∃ (m : ℕ) (f : Fin (m + 1) → σ × BStack Γ B),
            f ⟨0, Nat.zero_lt_succ m⟩ = (c₁.state, ⟨c₁.stack, h1⟩) ∧
            (∀ i : Fin m, epsStepB M B (f ⟨i.1, by omega⟩) = some (f ⟨i.1 + 1, by omega⟩)) ∧
            epsStepB M B (f ⟨m, Nat.lt_succ_self m⟩) = none ∧
            (c₁.input = [] ∧ f ⟨m, Nat.lt_succ_self m⟩ = (qf, ⟨[], Nat.zero_le B⟩) ∨
             ∃ (a : T ⊕ Unit) (ws : List (T ⊕ Unit)) (bs2 : σ × BStack Γ B),
               c₁.input = a :: ws ∧
               (match (f ⟨m, Nat.lt_succ_self m⟩).2.1 with
                | [] => False
                | γ :: rest => ∃ (hne : (M.step (f ⟨m, Nat.lt_succ_self m⟩).1 (some a) γ).Nonempty),
                    ∃ (hlen : (hne.choose.2 ++ rest).length ≤ B),
                      bs2 = (hne.choose.1, ⟨hne.choose.2 ++ rest, hlen⟩)) ∧
               PDADerivesBounded M B ⟨bs2.1, ws, bs2.2.1⟩ ⟨qf, [], []⟩) := by
      intro c₁ c₂ hb; induction hb with
      | refl c hc =>
          intro h2 h1; subst h2
          refine ⟨0, fun _ => (qf, ⟨[], Nat.zero_le B⟩), rfl, fun i => Fin.elim0 i, by simp [epsStepB],
            Or.inl ⟨rfl, rfl⟩⟩
      | @head c₁ c₂ c₃ h1 hst hrest ih =>
          intro h3 _; subst h3
          have h2 : c₂.stack.length ≤ B := by cases hrest with | refl _ h => exact h | head h _ _ => exact h
          cases hst with
          | @epsilon q1 q2 inp γ rest pushed hm =>
              have hne : (M.step q1 none γ).Nonempty := ⟨(q2, pushed), hm⟩
              have hch : hne.choose = (q2, pushed) :=
                Finset.card_le_one.mp (hdet.1 q1 γ) _ hne.choose_spec _ hm
              have hstep0 : epsStepB M B (q1, ⟨γ :: rest, h1⟩) = some (q2, ⟨pushed ++ rest, h2⟩) := by
                classical
                unfold epsStepB; dsimp only; simp only [hne, ↓reduceDIte]
                have h1' : hne.choose.1 = q2 := congrArg Prod.fst hch
                have h2' : hne.choose.2 = pushed := congrArg Prod.snd hch
                have hl : (hne.choose.2 ++ rest).length ≤ B := by rw [h2']; exact h2
                simp only [hl, ↓reduceDIte]
                exact congrArg some (Prod.ext h1' (Subtype.ext (by simp [h2'])))
              rcases ih rfl h2 with ⟨m, f, hf0, hfstep, hfstop, hfend⟩
              let f' : Fin (m + 2) → σ × BStack Γ B := fun i =>
                if hi : i.1 = 0 then (q1, ⟨γ :: rest, h1⟩) else f ⟨i.1 - 1, by omega⟩
              refine ⟨m + 1, f', by simp [f'], ?_, by simpa [f'] using hfstop, ?_⟩
              · intro ⟨i, hi⟩; cases i with
                | zero =>
                    change epsStepB M B (f' ⟨0, by omega⟩) = some (f' ⟨1, by omega⟩)
                    simp only [f', ↓reduceDIte, Nat.one_ne_zero, Nat.sub_self, hf0]
                    exact hstep0
                | succ j => simpa [f'] using hfstep ⟨j, by omega⟩
              · simpa [f'] using hfend
          | @consume q1 q2 a ws γ rest pushed hm =>
              have hnoEps : M.step q1 none γ = ∅ := by
                by_contra hneE
                have hne' : (M.step q1 none γ).Nonempty := Finset.nonempty_iff_ne_empty.mpr hneE
                have h0 := hdet.2.2 q1 γ hne' a
                rw [h0] at hm; exact Finset.notMem_empty _ hm
              have hstop : epsStepB M B (q1, ⟨γ :: rest, h1⟩) = none := by
                classical
                unfold epsStepB; simp [hnoEps]
              have hne : (M.step q1 (some a) γ).Nonempty := ⟨(q2, pushed), hm⟩
              have hch : hne.choose = (q2, pushed) :=
                Finset.card_le_one.mp (hdet.2.1 q1 a γ) _ hne.choose_spec _ hm
              have h1' : hne.choose.1 = q2 := congrArg Prod.fst hch
              have h2' : hne.choose.2 = pushed := congrArg Prod.snd hch
              have hl : (hne.choose.2 ++ rest).length ≤ B := by rw [h2']; exact h2
              have hbs2 : ((q2, (⟨pushed ++ rest, h2⟩ : BStack Γ B)) : σ × BStack Γ B) =
                  (hne.choose.1, ⟨hne.choose.2 ++ rest, hl⟩) :=
                Prod.ext h1'.symm (Subtype.ext (by simp [h2']))
              refine ⟨0, fun _ => (q1, ⟨γ :: rest, h1⟩), rfl, fun i => Fin.elim0 i, hstop,
                Or.inr ⟨a, ws, (q2, ⟨pushed ++ rest, h2⟩), rfl, ⟨hne, hl, hbs2⟩, hrest⟩⟩
    rcases pdaDerivesBounded_to_n hbd with ⟨n, hn⟩
    rcases hbuild hbd rfl bs.2.2 with ⟨m, f, hf0, hfstep, hfstop, hfend⟩
    have hcl := epsCloseB_of_eps_chain hdet B bs (f ⟨m, Nat.lt_succ_self m⟩)
      (fun t ht => ⟨f ⟨t, by omega⟩, f ⟨t + 1, by omega⟩, hfstep ⟨t, ht⟩⟩)
      f hf0 rfl hfstep hfstop hn
    refine ⟨f ⟨m, Nat.lt_succ_self m⟩, hcl, ?_⟩
    rcases hfend with ⟨hw, hfin⟩ | ⟨a, ws, bs2, hw, htok, hrest⟩
    · exact Or.inl ⟨hw, hfin⟩
    · refine Or.inr ⟨a, ws, bs2, hw, ?_, hrest⟩
      classical
      unfold stepTokB; rw [hcl]; dsimp only
      cases hs1 : (f ⟨m, Nat.lt_succ_self m⟩).2.1 with
      | nil => rw [hs1] at htok; exact False.elim htok
      | cons γ rest =>
          rw [hs1] at htok; rcases htok with ⟨hne, hlen, hbs2⟩
          simp only [hne, hlen, ↓reduceDIte, hbs2]
  intro u; induction u with
  | nil =>
      intro bs qf hbd
      rcases heps_chain hbd with ⟨bs1, hcl1, ⟨hnil, _⟩ | ⟨a, ws, bs2, hw, htok, hrest⟩⟩
      · simp [endMarkerEncode] at hnil
      · simp [endMarkerEncode] at hw; rcases hw with ⟨rfl, rfl⟩
        rcases heps_chain hrest with ⟨bs3, hcl3, ⟨_, hfin⟩ | ⟨_, _, _, hnil, _, _⟩⟩
        · exact ⟨bs, bs2, qf, rfl, htok, by rw [hfin] at hcl3; exact hcl3⟩
        · cases hnil
  | cons a us ih =>
      intro bs qf hbd
      rcases heps_chain hbd with ⟨bs1, _, ⟨hnil, _⟩ | ⟨tok, ws, bs2, hw, htok, hrest⟩⟩
      · simp [endMarkerEncode] at hnil
      · simp [endMarkerEncode] at hw; rcases hw with ⟨rfl, rfl⟩
        simp only [DFA.evalFrom, List.foldl_cons, dpdaBoundedToDFA, Option.bind_some, htok]
        exact ih bs2 qf hrest

/-- Exact language equality for `dpdaBoundedToDFA` under `StackHeightBounded M B` (`1 ≤ B`). -/
theorem dpdaBoundedToDFA_accepts_eq {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    {M : PDA (T ⊕ Unit) σ Γ} (hdet : M.IsDeterministic) {B : ℕ} (hB1 : 1 ≤ B)
    (hB : StackHeightBounded M B) :
    (dpdaBoundedToDFA M B).accepts = { w : List T | endMarkerEncode w ∈ M.accepts } := by
  ext w; change (dpdaBoundedToDFA M B).eval w ∈ (dpdaBoundedToDFA M B).accept ↔ endMarkerEncode w ∈ M.accepts
  simp only [DFA.eval, dpdaBoundedToDFA, hB1, ↓reduceDIte]
  constructor
  · rintro ⟨bs, bs', qf, hev, hend, hcl⟩
    have d1 := dpdaBoundedToDFA_evalFrom_sound M B w (M.start, ⟨[M.startStack], hB1⟩) bs hev [Sum.inr ()]
    have d2 := stepTokB_sound M B hend []
    have d3 := epsCloseB_sound M B _ hcl []
    exact ⟨qf, d1.trans (d2.trans d3)⟩
  · rintro ⟨qf, hder⟩
    exact dpdaBoundedToDFA_complete hdet B w (M.start, ⟨[M.startStack], hB1⟩) qf (hB _ qf hder)

/-- Any language accepted by a stack-height-bounded deterministic PDA is regular. -/
theorem stackBounded_dpda_isRegular {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    {M : PDA (T ⊕ Unit) σ Γ} (hdet : M.IsDeterministic) {B : ℕ} (hB1 : 1 ≤ B)
    (hB : StackHeightBounded M B) {L : Language T}
    (hL : M.accepts = (fun w : List T => endMarkerEncode w) '' L) : L.IsRegular := by
  refine ⟨Option (σ × BStack Γ B), inferInstance, dpdaBoundedToDFA M B, ?_⟩
  rw [dpdaBoundedToDFA_accepts_eq hdet hB1 hB, hL]
  ext w; change (endMarkerEncode w ∈ (fun u : List T => endMarkerEncode u) '' L) ↔ w ∈ L
  exact ⟨fun ⟨u, hu, heq⟩ => endMarkerEncode_injective heq ▸ hu, fun hw => ⟨w, hw, rfl⟩⟩

/-- Embed any finite-state `DFA` into a rank-acyclic `KnuthDPDA` (`rank = 0`, 1-symbol stack). -/
noncomputable def dfaToKnuthDPDA {T Q : Type} [Fintype Q] [DecidableEq Q] (D : DFA T Q) :
    KnuthDPDA T where
  Q1 := Q
  Q2 := Unit
  Γ := Unit
  instFinQ1 := inferInstance
  instDecQ1 := inferInstance
  instFinQ2 := inferInstance
  instDecQ2 := inferInstance
  instFinΓ := inferInstance
  instDecΓ := inferInstance
  q0 := D.start
  Z0 := ()
  qAcc := ()
  step1 q _ := .read (fun a => .push1 (D.step q a) ())
    (letI := Classical.propDecidable; if q ∈ D.accept then .pop () else .reject)
  step2 _ _ := .epsPop ()
  rank _ := 0
  rank_epsPush1 := by intro _ _ _ _ h; cases h
  rank_epsPush2 := by intro _ _ _ _ _ h; cases h
  rank_endPush1 := by intro _ _ _ _ _ _ h1 h2; cases h1; split_ifs at h2
  rank_endPush2 := by intro _ _ _ _ _ _ _ h1 h2; cases h1; split_ifs at h2
  rank_p2Push1 := by intro _ _ _ _ h; cases h
  rank_p2Push2 := by intro _ _ _ _ _ h; cases h

private theorem dfaToKnuthDPDA_runSteps {T Q : Type} [Fintype Q] [DecidableEq Q] (D : DFA T Q) :
    ∀ (w : List T) (q : Q),
      (dfaToKnuthDPDA D).runSteps w.length ⟨.inl q, [()], w⟩ = some ⟨.inl (D.evalFrom q w), [()], []⟩
  | [], _ => rfl
  | a :: ws, q => by
      change (dfaToKnuthDPDA D).runSteps (ws.length + 1) ⟨.inl q, [()], a :: ws⟩ = _
      rw [KnuthDPDA.runSteps]
      exact dfaToKnuthDPDA_runSteps D ws (D.step q a)

private theorem dfaToKnuthDPDA_sound {T Q : Type} [Fintype Q] [DecidableEq Q] (D : DFA T Q) :
    ∀ (m : ℕ) (q : Q) (w : List T),
      (dfaToKnuthDPDA D).runSteps m ⟨.inl q, [()], w⟩ = some (dfaToKnuthDPDA D).acceptCfg →
      D.evalFrom q w ∈ D.accept := by
  intro m; induction m with
  | zero => intro q w h0; simp [KnuthDPDA.runSteps, KnuthDPDA.acceptCfg] at h0
  | succ k ih =>
      intro q w hm; simp only [KnuthDPDA.runSteps] at hm
      cases w with
      | nil =>
          classical
          dsimp only [KnuthDPDA.stepCfg, dfaToKnuthDPDA] at hm
          split_ifs at hm with hacc
          · exact hacc
      | cons a ws => exact ih (D.step q a) ws hm

/-- Exact language preservation for `dfaToKnuthDPDA`. -/
theorem dfaToKnuthDPDA_language_eq {T Q : Type} [Fintype Q] [DecidableEq Q] (D : DFA T Q) :
    (dfaToKnuthDPDA D).language = D.accepts := by
  ext w; change (∃ m, (dfaToKnuthDPDA D).runSteps m ⟨.inl D.start, [()], w⟩ =
      some (dfaToKnuthDPDA D).acceptCfg) ↔ D.evalFrom D.start w ∈ D.accept
  constructor
  · rintro ⟨m, hm⟩; exact dfaToKnuthDPDA_sound D m D.start w hm
  · intro hacc
    refine ⟨w.length + 1, ?_⟩
    have h1 := dfaToKnuthDPDA_runSteps D w D.start
    have h2 : (dfaToKnuthDPDA D).runSteps 1 ⟨.inl (D.evalFrom D.start w), [()], []⟩ =
        some (dfaToKnuthDPDA D).acceptCfg := by
      classical
      simp [KnuthDPDA.runSteps, KnuthDPDA.stepCfg, dfaToKnuthDPDA, KnuthDPDA.acceptCfg, hacc]
    exact runSteps_add (dfaToKnuthDPDA D) w.length 1 h1 h2

/-- Finite-state `DFA` description over `Fin S` for finite-search regularity decision procedures. -/
abbrev FinDFA (T : Type) (S : ℕ) := (Fin S → T → Fin S) × Fin S × Finset (Fin S)

/-- Decode a `FinDFA T S` into a `DFA T (Fin S)`. -/
def FinDFA.toDFA {T : Type} {S : ℕ} (d : FinDFA T S) : DFA T (Fin S) where
  step := d.1
  start := d.2.1
  accept := (d.2.2 : Set (Fin S))

/-- Cutoff-certified decidability of `DPDA = DFA` equivalence via `dpdaToDetFOG`. -/
noncomputable def dpda_equiv_dfa_decidable_of_cutoff {T Q : Type} [ListEnum (T ⊕ Unit)]
    [Fintype Q] [DecidableEq Q] (K : KnuthDPDA T) (D : DFA T Q) (cutoff fuel : ℕ)
    (hNorm₁ : ∀ w : List (T ⊕ Unit), w.length ≤ cutoff →
      ∃ b, detFOGAcceptsBool (dpdaToDetFOG K) fuel (dpdaToDetFOG K).start w = some b)
    (hNorm₂ : ∀ w : List (T ⊕ Unit), w.length ≤ cutoff →
      ∃ b, detFOGAcceptsBool (dpdaToDetFOG (dfaToKnuthDPDA D)) fuel
        (dpdaToDetFOG (dfaToKnuthDPDA D)).start w = some b)
    (hCut : EqLv (dpdaToDetFOG K) (dpdaToDetFOG (dfaToKnuthDPDA D)) cutoff
        (dpdaToDetFOG K).start (dpdaToDetFOG (dfaToKnuthDPDA D)).start →
      (dpdaToDetFOG K).language = (dpdaToDetFOG (dfaToKnuthDPDA D)).language) :
    Decidable (K.language = D.accepts) :=
  @decidable_of_iff _ _
    (by rw [← dfaToKnuthDPDA_language_eq D, dpda_equiv_iff_detFOG_equiv])
    (detFOG_equiv_decidable_of_cutoff (dpdaToDetFOG K) (dpdaToDetFOG (dfaToKnuthDPDA D))
      cutoff fuel hNorm₁ hNorm₂ hCut)

/-- Cutoff-certified decidability of bounded-state `DPDA ∈ REG(S)` (Stearns 1967 / Valiant 1975).
Instantiate `S := valiant75Bound (Fintype.card K.Q1) (Fintype.card K.Γ)` for the Valiant bound. -/
noncomputable def dpda_regularity_decidable_of_bound {T : Type} [Fintype T] [DecidableEq T]
    [ListEnum (T ⊕ Unit)] (K : KnuthDPDA T) (S cutoff fuel : ℕ)
    (hNorm₁ : ∀ w : List (T ⊕ Unit), w.length ≤ cutoff →
      ∃ b, detFOGAcceptsBool (dpdaToDetFOG K) fuel (dpdaToDetFOG K).start w = some b)
    (hNorm₂ : ∀ (d : FinDFA T S) (w : List (T ⊕ Unit)), w.length ≤ cutoff →
      ∃ b, detFOGAcceptsBool (dpdaToDetFOG (dfaToKnuthDPDA d.toDFA)) fuel
        (dpdaToDetFOG (dfaToKnuthDPDA d.toDFA)).start w = some b)
    (hCut : ∀ d : FinDFA T S,
      EqLv (dpdaToDetFOG K) (dpdaToDetFOG (dfaToKnuthDPDA d.toDFA)) cutoff
        (dpdaToDetFOG K).start (dpdaToDetFOG (dfaToKnuthDPDA d.toDFA)).start →
      (dpdaToDetFOG K).language = (dpdaToDetFOG (dfaToKnuthDPDA d.toDFA)).language) :
    Decidable (∃ d : FinDFA T S, K.language = d.toDFA.accepts) :=
  letI : ∀ d : FinDFA T S, Decidable (K.language = d.toDFA.accepts) := fun d =>
    dpda_equiv_dfa_decidable_of_cutoff K d.toDFA cutoff fuel hNorm₁ (hNorm₂ d) (hCut d)
  Fintype.decidableExistsFintype

/-- Cutoff-certified decidability of `DPDA = L(G)` equivalence for an `LL(k)` grammar `G`. -/
noncomputable def dpda_equiv_llk_decidable_of_cutoff {N T : Type} [Fintype T] [DecidableEq T]
    [DecidableEq N] [ListEnum (T ⊕ Unit)] (K : KnuthDPDA T) (G : LRGrammar N T) (k : ℕ)
    (hk : 1 ≤ k) (hLL : IsLLk G k) (cutoff fuel : ℕ)
    (hNorm₁ : ∀ w : List (T ⊕ Unit), w.length ≤ cutoff →
      ∃ b, detFOGAcceptsBool (dpdaToDetFOG K) fuel (dpdaToDetFOG K).start w = some b)
    (hNorm₂ : ∀ w : List (T ⊕ Unit), w.length ≤ cutoff →
      ∃ b, detFOGAcceptsBool (dpdaToDetFOG (atlasToKnuthDPDA (llkPredPDA G k))) fuel
        (dpdaToDetFOG (atlasToKnuthDPDA (llkPredPDA G k))).start w = some b)
    (hCut : EqLv (dpdaToDetFOG K) (dpdaToDetFOG (atlasToKnuthDPDA (llkPredPDA G k))) cutoff
        (dpdaToDetFOG K).start (dpdaToDetFOG (atlasToKnuthDPDA (llkPredPDA G k))).start →
      (dpdaToDetFOG K).language = (dpdaToDetFOG (atlasToKnuthDPDA (llkPredPDA G k))).language) :
    Decidable (K.language = language G) := by
  have hEq : (atlasToKnuthDPDA (llkPredPDA G k)).language = language G := by
    have hS : ∀ X ∈ ([Sym.nt G.start] : List (Sym N T)), X ∈ usedSyms G := fun X hX => by
      simp at hX; subst hX; exact mem_usedSyms_start G
    have hacc : (llkPredPDA G k).accepts = (fun w : List T => endMarkerEncode w) '' language G := by
      ext z; change z ∈ (llkPredPDA G k).accepts ↔ z ∈ (fun w : List T => endMarkerEncode w) '' language G
      constructor
      · rintro ⟨qf, hder⟩
        rcases (pdaDerives_iff_exists_n (llkPredPDA G k)).mp hder with ⟨n, hn⟩
        cases n with
        | zero => cases hn
        | succ m => cases hn with | succ h1 hrem => cases h1 with
          | consume hm => simp [llkPredPDA] at hm
          | epsilon hm =>
              dsimp only [llkPredPDA] at hm; obtain ⟨rfl, rfl⟩ := Finset.mem_singleton.mp hm
              rcases (llkPredPDA_sound G k m ⟨[], Nat.zero_le k⟩ false z [.nt G.start] hS qf
                (by simpa using hrem)).1 rfl with ⟨w, rfl, hd⟩
              exact ⟨w, leftmostDeriv_to_rightmostDeriv (by simpa using hd), rfl⟩
      · rintro ⟨w, hw, rfl⟩
        have hinit : PDAStep (llkPredPDA G k) ⟨.init, endMarkerEncode w, [none]⟩
            ⟨.run ⟨[], Nat.zero_le k⟩ false, endMarkerEncode w, annotateLLStack G k [.nt G.start] hS⟩ := by
          simpa using (PDAStep.epsilon (M := llkPredPDA G k) (q := .init) (q' := .run ⟨[], Nat.zero_le k⟩ false)
            (w := endMarkerEncode w) (γ := none) (s := []) (pushed := annotateLLStack G k [.nt G.start] hS)
            (by simp [llkPredPDA]))
        have drun := llkPredPDA_complete G k hk hLL (rightmostDeriv_to_leftmostDeriv hw)
          [] [.nt G.start] hS ⟨[], Nat.zero_le k⟩ false w rfl .refl (fun h => Bool.noConfusion h) w rfl rfl
        exact ⟨.done, .head hinit (by simpa using drun)⟩
    have hlang : (atlasToKnuthDPDA (llkPredPDA G k)).language =
        { w : List T | endMarkerEncode w ∈ (llkPredPDA G k).accepts } := by
      ext w; exact atlasToKnuthDPDA_accepts_iff (llkPredPDA G k) (llkPredPDA_det G k) w
    rw [hlang, hacc]; ext w; change (endMarkerEncode w ∈ (fun u : List T => endMarkerEncode u) '' language G) ↔ _
    exact ⟨fun ⟨u, hu, h⟩ => endMarkerEncode_injective h ▸ hu, fun hw => ⟨w, hw, rfl⟩⟩
  exact @decidable_of_iff _ _
    (by rw [← hEq, dpda_equiv_iff_detFOG_equiv])
    (detFOG_equiv_decidable_of_cutoff (dpdaToDetFOG K) (dpdaToDetFOG (atlasToKnuthDPDA (llkPredPDA G k)))
      cutoff fuel hNorm₁ hNorm₂ hCut)

/-! ### State Succinctness Separations (Stearns '67 & Valiant '75) -/

/-- Unary singleton language `{ true^{2^n} }`. -/
def L_pow2Len (n : ℕ) : Language Bool := { List.replicate (2 ^ n) true }

/-- `2`-state, `(n + 2)`-stack-symbol deterministic PDA accepting `{ endMarkerEncode (true^{2^n}) }`. -/
def pow2LenPDA (n : ℕ) : PDA (Bool ⊕ Unit) Bool (Option (Fin (n + 1))) where
  start := false
  startStack := none
  step q aOpt top := match q, aOpt, top with
    | false, none, none => {(true, [some ⟨n, Nat.lt_succ_self n⟩, none])}
    | true, none, some x => match hk : x.1 with
        | 0 => ∅
        | k + 1 => {(true, [some ⟨k, by have := x.2; omega⟩, some ⟨k, by have := x.2; omega⟩])}
    | true, some (.inl true), some x => if x.1 = 0 then {(true, [])} else ∅
    | true, some (.inr ()), none => {(true, [])}
    | _, _, _ => ∅

private theorem pow2LenPDA_det (n : ℕ) : (pow2LenPDA n).IsDeterministic := by
  refine ⟨fun q top => ?_, fun q a top => ?_, fun q top hne a => ?_⟩
  · cases q <;> cases top with
    | none => simp [pow2LenPDA]
    | some x => rcases x with ⟨k, hk⟩; cases k <;> simp [pow2LenPDA]
  · cases q <;> cases a with
    | inl b => cases b <;> cases top with
      | none => simp [pow2LenPDA]
      | some x => rcases x with ⟨k, hk⟩; cases k <;> simp [pow2LenPDA]
    | inr u => cases u; cases top with
      | none => simp [pow2LenPDA]
      | some x => rcases x with ⟨k, hk⟩; cases k <;> simp [pow2LenPDA]
  · cases q with
    | false => cases a <;> cases top <;> simp [pow2LenPDA] at hne ⊢
    | true => cases top with
      | none => simp [pow2LenPDA] at hne
      | some x => rcases x with ⟨k, hk⟩; cases k with
        | zero => simp [pow2LenPDA] at hne
        | succ _ => cases a with | inl b => cases b <;> simp [pow2LenPDA] | inr u => cases u; simp [pow2LenPDA]

private theorem pow2LenPDA_expand (n : ℕ) :
    ∀ (k : ℕ) (hk : k < n + 1) (rem : List (Bool ⊕ Unit)) (s : List (Option (Fin (n + 1)))),
      PDADerives (pow2LenPDA n)
        ⟨true, (List.replicate (2 ^ k) true).map Sum.inl ++ rem, some ⟨k, hk⟩ :: s⟩ ⟨true, rem, s⟩
  | 0, hk, rem, s => .single (by
      simpa using (PDAStep.consume (M := pow2LenPDA n) (q := true) (q' := true) (a := .inl true)
        (w := rem) (γ := some ⟨0, hk⟩) (s := s) (pushed := []) (by simp [pow2LenPDA])))
  | k + 1, hk, rem, s => by
      have hst : PDAStep (pow2LenPDA n)
          ⟨true, (List.replicate (2 ^ (k + 1)) true).map Sum.inl ++ rem, some ⟨k + 1, hk⟩ :: s⟩
          ⟨true, (List.replicate (2 ^ (k + 1)) true).map Sum.inl ++ rem,
            some ⟨k, by omega⟩ :: some ⟨k, by omega⟩ :: s⟩ := by
        simpa using (PDAStep.epsilon (M := pow2LenPDA n) (q := true) (q' := true)
          (w := (List.replicate (2 ^ (k + 1)) true).map Sum.inl ++ rem) (γ := some ⟨k + 1, hk⟩)
          (s := s) (pushed := [some ⟨k, by omega⟩, some ⟨k, by omega⟩]) (by simp [pow2LenPDA]))
      have hsplit : (List.replicate (2 ^ (k + 1)) true).map Sum.inl ++ rem =
          (List.replicate (2 ^ k) true).map Sum.inl ++ ((List.replicate (2 ^ k) true).map Sum.inl ++ rem) := by
        rw [Nat.pow_succ, Nat.mul_two, List.replicate_add, List.map_append, List.append_assoc]
      have d1 := pow2LenPDA_expand n k (by omega) ((List.replicate (2 ^ k) true).map Sum.inl ++ rem)
        (some ⟨k, by omega⟩ :: s)
      have d2 := pow2LenPDA_expand n k (by omega) rem s
      exact .head hst (by rw [hsplit]; exact d1.trans d2)

private def pow2Weight {n : ℕ} : List (Option (Fin (n + 1))) → ℕ
  | [] => 0 | none :: s => pow2Weight s | some ⟨k, _⟩ :: s => 2 ^ k + pow2Weight s

private theorem pow2LenPDA_sound (n : ℕ) :
    ∀ {m : ℕ} {w : List (Bool ⊕ Unit)} {s : List (Option (Fin (n + 1)))} {qf : Bool},
      PDADerivesN (pow2LenPDA n) m ⟨true, w, s⟩ ⟨qf, [], []⟩ →
      (s = [] → w = []) ∧
      (∀ t : List (Option (Fin (n + 1))), s = t ++ [none] → (∀ x ∈ t, x ≠ none) →
        w = endMarkerEncode (List.replicate (pow2Weight t) true)) := by
  intro m; induction m with
  | zero =>
      intro w s qf h0; cases h0
      exact ⟨fun _ => rfl, fun t ht _ => by cases t <;> simp at ht⟩
  | succ m ih =>
      intro w s qf hn; cases hn with | succ hst hrem => cases hst with
      | @consume _ q' a ws γ rest pushed hm =>
          cases γ with
          | none =>
              cases a with
              | inl b => cases b <;> simp [pow2LenPDA] at hm
              | inr u =>
                  cases u; simp only [pow2LenPDA, Finset.mem_singleton, Prod.mk.injEq] at hm
                  obtain ⟨rfl, rfl⟩ := hm
                  constructor
                  · intro h; cases h
                  · intro t ht hnn
                    cases t with
                    | nil =>
                        simp at ht; subst ht
                        obtain rfl := (ih hrem).1 rfl; rfl
                    | cons x _ =>
                        simp at ht; exact absurd ht.1.symm (hnn x (by simp))
          | some x =>
              rcases x with ⟨k, hk⟩; cases k with
              | succ _ => cases a with
                  | inl b => cases b <;> simp [pow2LenPDA] at hm
                  | inr u => cases u; simp [pow2LenPDA] at hm
              | zero =>
                  cases a with
                  | inr u => cases u; simp [pow2LenPDA] at hm
                  | inl b => cases b with
                    | false => simp [pow2LenPDA] at hm
                    | true =>
                        simp only [pow2LenPDA, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at hm
                        obtain ⟨rfl, rfl⟩ := hm
                        constructor
                        · intro h; cases h
                        · intro t ht hnn; cases t with
                          | nil => simp at ht
                          | cons y ys =>
                              simp only [List.cons_append, List.cons.injEq] at ht
                              obtain ⟨rfl, rfl⟩ := ht
                              have hws := (ih hrem).2 ys rfl (fun z hz => hnn z (by simp [hz]))
                              rw [show pow2Weight (some ⟨0, hk⟩ :: ys) = pow2Weight ys + 1 by simp [pow2Weight]; omega,
                                List.replicate_succ]
                              simp [endMarkerEncode, hws]
      | @epsilon _ _ _ γ rest pushed hm =>
          cases γ with
          | none => simp [pow2LenPDA] at hm
          | some x =>
              rcases x with ⟨k, hk⟩; cases k with
              | zero => simp [pow2LenPDA] at hm
              | succ j =>
                  simp only [pow2LenPDA, Finset.mem_singleton, Prod.mk.injEq] at hm
                  obtain ⟨rfl, rfl⟩ := hm
                  constructor
                  · intro h; cases h
                  · intro t ht hnn; cases t with
                    | nil => simp at ht
                    | cons y ys =>
                        simp only [List.cons_append, List.cons.injEq] at ht
                        obtain ⟨rfl, rfl⟩ := ht
                        have hrem' := (ih hrem).2 (some ⟨j, by omega⟩ :: some ⟨j, by omega⟩ :: ys)
                          (by simp) (fun z hz => by
                            simp only [List.mem_cons] at hz
                            rcases hz with rfl | rfl | h' <;> [simp; simp; exact hnn z (by simp [h'])])
                        rw [hrem']; congr 2
                        simp [pow2Weight, Nat.pow_succ, Nat.mul_two, Nat.add_assoc]

/-- Exact acceptance and `≥ 2^n + 1` DFA state lower bound for `L_pow2Len n`. -/
theorem pow2Len_succinctness (n : ℕ) :
    ((pow2LenPDA n).IsDeterministic ∧
     (pow2LenPDA n).accepts = (fun w : List Bool => endMarkerEncode w) '' L_pow2Len n) ∧
    (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q), D.accepts = L_pow2Len n → 2 ^ n + 1 ≤ Fintype.card Q) := by
  refine ⟨⟨pow2LenPDA_det n, ?_⟩, ?_⟩
  · ext z; constructor
    · rintro ⟨qf, hder⟩
      rcases (pdaDerives_iff_exists_n (pow2LenPDA n)).mp hder with ⟨m, hm⟩
      cases m with
      | zero => cases hm
      | succ m' => cases hm with | succ h1 hrem => cases h1 with
        | @consume _ _ a _ _ _ _ hmC => cases a with
          | inl b => cases b <;> simp [pow2LenPDA] at hmC
          | inr u => cases u; simp [pow2LenPDA] at hmC
        | epsilon hmE =>
            simp only [pow2LenPDA, Finset.mem_singleton, Prod.mk.injEq] at hmE
            obtain ⟨rfl, rfl⟩ := hmE
            have hz := (pow2LenPDA_sound n hrem).2 [some ⟨n, Nat.lt_succ_self n⟩] rfl (by simp)
            exact ⟨List.replicate (2 ^ n) true, rfl, by simpa [pow2Weight] using hz.symm⟩
    · rintro ⟨w, hw, rfl⟩; obtain rfl : w = List.replicate (2 ^ n) true := hw
      have h0 : PDAStep (pow2LenPDA n) ⟨false, endMarkerEncode (List.replicate (2 ^ n) true), [none]⟩
          ⟨true, endMarkerEncode (List.replicate (2 ^ n) true), [some ⟨n, Nat.lt_succ_self n⟩, none]⟩ := by
        simpa using (PDAStep.epsilon (M := pow2LenPDA n) (q := false) (q' := true)
          (w := endMarkerEncode (List.replicate (2 ^ n) true)) (γ := none) (s := [])
          (pushed := [some ⟨n, Nat.lt_succ_self n⟩, none]) (by simp [pow2LenPDA]))
      have h1 := pow2LenPDA_expand n n (Nat.lt_succ_self n) [Sum.inr ()] [none]
      have h2 : PDAStep (pow2LenPDA n) ⟨true, [Sum.inr ()], [none]⟩ ⟨true, [], []⟩ := by
        simpa using (PDAStep.consume (M := pow2LenPDA n) (q := true) (q' := true) (a := .inr ())
          (w := []) (γ := none) (s := []) (pushed := []) (by simp [pow2LenPDA]))
      exact ⟨true, .head h0 (h1.trans (.single h2))⟩
  · intro Q _ D hD
    let f : Fin (2 ^ n + 1) → Q := fun i => D.eval (List.replicate i.1 true)
    have hinj : Function.Injective f := by
      intro i j hij; by_contra hne
      have h1 : D.eval (List.replicate i.1 true ++ List.replicate (2 ^ n - i.1) true) ∈ D.accept := by
        change List.replicate i.1 true ++ List.replicate (2 ^ n - i.1) true ∈ D.accepts
        rw [hD, ← List.replicate_add, show i.1 + (2 ^ n - i.1) = 2 ^ n by omega]; rfl
      rw [DFA.eval, DFA.evalFrom_of_append] at h1
      have h2 : List.replicate j.1 true ++ List.replicate (2 ^ n - i.1) true ∈ D.accepts := by
        change D.eval (List.replicate j.1 true ++ List.replicate (2 ^ n - i.1) true) ∈ D.accept
        rw [DFA.eval, DFA.evalFrom_of_append]; change D.evalFrom (f j) _ ∈ D.accept
        rw [← hij]; exact h1
      rw [hD, ← List.replicate_add] at h2
      have hlen := congrArg List.length (Set.mem_singleton_iff.mp h2)
      simp at hlen; omega
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective f hinj

/-- Fixed-length even palindrome language `L_palFixed n = { u ++ u.reverse | |u| = n }`. -/
def L_palFixed (n : ℕ) : Language Bool := { w | ∃ u : List Bool, u.length = n ∧ w = u ++ u.reverse }

/-- `(n + 2)`-state, `3`-stack-symbol deterministic PDA accepting `L_palFixed n`. -/
def palFixedPDA (n : ℕ) : PDA (Bool ⊕ Unit) (Option (Fin (n + 1))) (Option Bool) where
  start := some ⟨0, Nat.zero_lt_succ n⟩
  startStack := none
  step q aOpt top := match q, aOpt, top with
    | some ⟨k, hk⟩, some (.inl b), top =>
        if hlt : k < n then {(some ⟨k + 1, by omega⟩, [some b, top])} else ∅
    | some ⟨k, _⟩, none, top => if k = n then {(none, [top])} else ∅
    | none, some (.inl b), some b' => if b = b' then {(none, [])} else ∅
    | none, some (.inr ()), none => {(none, [])}
    | _, _, _ => ∅

private theorem palFixedPDA_det (n : ℕ) : (palFixedPDA n).IsDeterministic := by
  refine ⟨fun q top => ?_, fun q a top => ?_, fun q top hne a => ?_⟩
  · cases q with
    | none => simp [palFixedPDA]
    | some x => dsimp only [palFixedPDA]; split_ifs <;> simp
  · cases q with
    | none => cases a with
      | inl b => cases top with | none => simp [palFixedPDA] | some b' => dsimp only [palFixedPDA]; split_ifs <;> simp
      | inr u => cases u; cases top <;> simp [palFixedPDA]
    | some x => cases a with
      | inl b => dsimp only [palFixedPDA]; split_ifs <;> simp
      | inr u => cases u; simp [palFixedPDA]
  · cases q with
    | none => simp [palFixedPDA] at hne
    | some x =>
        rcases x with ⟨k, hk⟩
        dsimp only [palFixedPDA] at hne; split_ifs at hne with hkn
        · have hnot : ¬ k < n := by omega
          cases a with | inl _ => simp [palFixedPDA, hnot] | inr u => cases u; simp [palFixedPDA]
        · exact False.elim (Finset.not_nonempty_empty hne)

private theorem palFixedPDA_pop_iff (n : ℕ) :
    ∀ (s : List Bool) (w : List (Bool ⊕ Unit)),
      (∃ qf, PDADerives (palFixedPDA n) ⟨none, w, s.map some ++ [none]⟩ ⟨qf, [], []⟩) ↔
      w = endMarkerEncode s := by
  intro s; induction s with
  | nil =>
      intro w; constructor
      · rintro ⟨qf, hder⟩
        rcases (pdaDerives_iff_exists_n (palFixedPDA n)).mp hder with ⟨m, hm⟩
        cases m with
        | zero => cases hm
        | succ m' => cases hm with | succ h1 hrem => cases h1 with
          | epsilon hmE => simp [palFixedPDA] at hmE
          | @consume _ _ a _ _ _ _ hmC =>
              cases a with
              | inl _ => simp [palFixedPDA] at hmC
              | inr u =>
                  cases u; simp only [palFixedPDA, Finset.mem_singleton, Prod.mk.injEq] at hmC
                  obtain ⟨rfl, rfl⟩ := hmC
                  cases m' with
                  | zero => cases hrem; rfl
                  | succ _ => cases hrem with | succ h2 _ => exact False.elim (not_pdaStep_nil_stack h2)
      · rintro rfl
        exact ⟨none, .single (by simpa [endMarkerEncode] using (PDAStep.consume (M := palFixedPDA n)
          (q := none) (q' := none) (a := .inr ()) (w := []) (γ := none) (s := []) (pushed := [])
          (by simp [palFixedPDA])))⟩
  | cons b bs ih =>
      intro w; constructor
      · rintro ⟨qf, hder⟩
        rcases (pdaDerives_iff_exists_n (palFixedPDA n)).mp hder with ⟨m, hm⟩
        cases m with
        | zero => cases hm
        | succ m' => cases hm with | succ h1 hrem => cases h1 with
          | epsilon hmE => simp [palFixedPDA] at hmE
          | @consume _ q' tok ws _ _ pushed hmC =>
              cases tok with
              | inr u => cases u; simp [palFixedPDA] at hmC
              | inl b' =>
                  dsimp only [palFixedPDA] at hmC; split_ifs at hmC with hbb
                  · subst hbb; simp only [Finset.mem_singleton, Prod.mk.injEq] at hmC
                    obtain ⟨rfl, rfl⟩ := hmC
                    have hws := (ih ws).mp ⟨qf, (pdaDerives_iff_exists_n _).mpr ⟨m', by simpa using hrem⟩⟩
                    simp [endMarkerEncode, hws]
                  · exact False.elim (Finset.notMem_empty _ hmC)
      · rintro rfl
        have hst : PDAStep (palFixedPDA n)
            ⟨none, endMarkerEncode (b :: bs), some b :: (bs.map some ++ [none])⟩
            ⟨none, endMarkerEncode bs, bs.map some ++ [none]⟩ := by
          simpa [endMarkerEncode] using (PDAStep.consume (M := palFixedPDA n) (q := none) (q' := none)
            (a := .inl b) (w := endMarkerEncode bs) (γ := some b) (s := bs.map some ++ [none])
            (pushed := []) (by simp [palFixedPDA]))
        rcases (ih (endMarkerEncode bs)).mpr rfl with ⟨qf, drem⟩
        exact ⟨qf, .head hst drem⟩

private theorem palFixedPDA_push_iff (n : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ n) (s : List Bool) (w : List (Bool ⊕ Unit)),
      (∃ qf, PDADerives (palFixedPDA n)
        ⟨some ⟨n - r, by omega⟩, w, s.map some ++ [none]⟩ ⟨qf, [], []⟩) ↔
      ∃ u : List Bool, u.length = r ∧ w = endMarkerEncode (u ++ u.reverse ++ s) := by
  intro r; induction r with
  | zero =>
      intro _ s w; simp only [Nat.sub_zero]; constructor
      · rintro ⟨qf, hder⟩
        rcases (pdaDerives_iff_exists_n (palFixedPDA n)).mp hder with ⟨m, hm⟩
        cases m with
        | zero =>
            generalize hs0 : s.map some ++ [none] = stk at hm
            cases hm; simp at hs0
        | succ m' =>
            generalize hs0 : s.map some ++ [none] = stk at hm
            cases hm with | succ h1 hrem => cases h1 with
            | @consume _ _ a _ _ _ _ hmC => cases a with
              | inl _ => simp [palFixedPDA] at hmC | inr u => cases u; simp [palFixedPDA] at hmC
            | epsilon hmE =>
                simp only [palFixedPDA, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at hmE
                obtain ⟨rfl, rfl⟩ := hmE
                have hpop := (palFixedPDA_pop_iff n s w).mp
                  ⟨qf, (pdaDerives_iff_exists_n _).mpr ⟨m', by simpa [hs0] using hrem⟩⟩
                exact ⟨[], rfl, by simpa using hpop⟩
      · rintro ⟨u, hlen, rfl⟩; obtain rfl := List.eq_nil_of_length_eq_zero hlen
        have hsw : PDAStep (palFixedPDA n)
            ⟨some ⟨n, Nat.lt_succ_self n⟩, endMarkerEncode s, s.map some ++ [none]⟩
            ⟨none, endMarkerEncode s, s.map some ++ [none]⟩ := by
          cases hs : s.map some ++ [none] with
          | nil => simp at hs
          | cons γ rest =>
              simpa [← hs] using (PDAStep.epsilon (M := palFixedPDA n)
                (q := some ⟨n, Nat.lt_succ_self n⟩) (q' := none) (w := endMarkerEncode s)
                (γ := γ) (s := rest) (pushed := [γ]) (by simp [palFixedPDA]))
        rcases (palFixedPDA_pop_iff n s (endMarkerEncode s)).mpr rfl with ⟨qf, drem⟩
        exact ⟨qf, .head hsw drem⟩
  | succ r ih =>
      intro hr s w; have hlt : n - (r + 1) < n := by omega
      have hne_n : n - (r + 1) ≠ n := by omega
      constructor
      · rintro ⟨qf, hder⟩
        rcases (pdaDerives_iff_exists_n (palFixedPDA n)).mp hder with ⟨m, hm⟩
        cases m with
        | zero =>
            generalize hs0 : s.map some ++ [none] = stk at hm
            cases hm; simp at hs0
        | succ m' =>
            generalize hs0 : s.map some ++ [none] = stk at hm
            cases hm with | succ h1 hrem => cases h1 with
            | epsilon hmE => simp [palFixedPDA, hne_n] at hmE
            | @consume _ q' tok ws _ _ pushed hmC =>
                cases tok with
                | inr u => cases u; simp [palFixedPDA] at hmC
                | inl b =>
                    simp only [palFixedPDA, hlt, ↓reduceDIte, Finset.mem_singleton, Prod.mk.injEq] at hmC
                    obtain ⟨rfl, rfl⟩ := hmC
                    have hidx : (⟨n - (r + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨n - r, by omega⟩ := by
                      ext; dsimp; omega
                    have hrem' : ∃ qf, PDADerives (palFixedPDA n)
                        ⟨some ⟨n - r, by omega⟩, ws, (b :: s).map some ++ [none]⟩ ⟨qf, [], []⟩ :=
                      ⟨qf, (pdaDerives_iff_exists_n _).mpr ⟨m', by simpa [hidx, hs0] using hrem⟩⟩
                    rcases (ih (by omega) (b :: s) ws).mp hrem' with ⟨u, hu, rfl⟩
                    exact ⟨b :: u, by simp [hu], by simp [endMarkerEncode, List.reverse_cons, List.append_assoc]⟩
      · rintro ⟨u, hu, rfl⟩
        cases u with
        | nil => simp at hu
        | cons b us =>
            have hst : PDAStep (palFixedPDA n)
                ⟨some ⟨n - (r + 1), by omega⟩, endMarkerEncode ((b :: us) ++ (b :: us).reverse ++ s),
                  s.map some ++ [none]⟩
                ⟨some ⟨n - r, by omega⟩, endMarkerEncode (us ++ us.reverse ++ (b :: s)),
                  (b :: s).map some ++ [none]⟩ := by
              have hidx : (⟨n - (r + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨n - r, by omega⟩ := by
                ext; dsimp; omega
              have hw : endMarkerEncode ((b :: us) ++ (b :: us).reverse ++ s) =
                  Sum.inl b :: endMarkerEncode (us ++ us.reverse ++ (b :: s)) := by
                simp [endMarkerEncode, List.reverse_cons, List.append_assoc]
              rw [hw]
              cases hs : s.map some ++ [none] with
              | nil => simp at hs
              | cons γ rest =>
                  simpa [hidx, ← hs] using (PDAStep.consume (M := palFixedPDA n)
                    (q := some ⟨n - (r + 1), by omega⟩) (q' := some ⟨n - (r + 1) + 1, by omega⟩)
                    (a := .inl b) (w := endMarkerEncode (us ++ us.reverse ++ (b :: s)))
                    (γ := γ) (s := rest) (pushed := [some b, γ]) (by simp [palFixedPDA, hlt]))
            rcases (ih (by omega) (b :: s) (endMarkerEncode (us ++ us.reverse ++ (b :: s)))).mpr
              ⟨us, by simp at hu; omega, rfl⟩ with ⟨qf, drem⟩
            exact ⟨qf, .head hst drem⟩

/-- Exponential (`n + 2` states, `3` stack symbols vs. `≥ 2^n` DFA states) and stack-height-`2^n`
doubly-exponential (`≥ 2^(2^n)` DFA states) succinctness separation for `L_palFixed`. -/
theorem palFixed_succinctness (n : ℕ) :
    ((palFixedPDA n).IsDeterministic ∧
     (palFixedPDA n).accepts = (fun w : List Bool => endMarkerEncode w) '' L_palFixed n) ∧
    (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q), D.accepts = L_palFixed n → 2 ^ n ≤ Fintype.card Q) ∧
    (∀ (Q : Type) [Fintype Q] (D : DFA Bool Q), D.accepts = L_palFixed (2 ^ n) →
      2 ^ (2 ^ n) ≤ Fintype.card Q) := by
  have hlb : ∀ (m : ℕ) (Q : Type) [Fintype Q] (D : DFA Bool Q),
      D.accepts = L_palFixed m → 2 ^ m ≤ Fintype.card Q := by
    intro m Q _ D hD
    let f : (Fin m → Bool) → Q := fun g => D.eval (List.ofFn g)
    have hinj : Function.Injective f := by
      intro g₁ g₂ hEq; by_contra hne
      have h1 : D.eval (List.ofFn g₁ ++ (List.ofFn g₁).reverse) ∈ D.accept := by
        change List.ofFn g₁ ++ (List.ofFn g₁).reverse ∈ D.accepts
        rw [hD]; exact ⟨List.ofFn g₁, List.length_ofFn, rfl⟩
      rw [DFA.eval, DFA.evalFrom_of_append] at h1
      have h2 : List.ofFn g₂ ++ (List.ofFn g₁).reverse ∈ D.accepts := by
        change D.eval (List.ofFn g₂ ++ (List.ofFn g₁).reverse) ∈ D.accept
        rw [DFA.eval, DFA.evalFrom_of_append]; change D.evalFrom (f g₂) _ ∈ D.accept
        rw [← hEq]; exact h1
      rw [hD] at h2; rcases h2 with ⟨u, hu, heq⟩
      have hpre := congrArg (List.take m) heq
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
        List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)] at hpre
      have hsuf := congrArg (List.drop m) heq
      rw [List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp),
        List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)] at hsuf
      simp only [List.nil_append] at hsuf
      have hrev : List.ofFn g₂ = List.ofFn g₁ := by
        rw [hpre]; exact List.reverse_injective hsuf.symm
      exact hne (List.ofFn_injective hrev.symm)
    simpa [Fintype.card_pi, Fintype.card_bool] using Fintype.card_le_of_injective f hinj
  refine ⟨⟨palFixedPDA_det n, ?_⟩, hlb n, hlb (2 ^ n)⟩
  ext z; have h0 := palFixedPDA_push_iff n n (le_refl n) [] z
  simp only [Nat.sub_self, List.map_nil, List.nil_append, List.append_nil] at h0
  change (∃ qf, PDADerives (palFixedPDA n) ⟨some ⟨0, Nat.zero_lt_succ n⟩, z, [none]⟩ ⟨qf, [], []⟩) ↔ _
  rw [h0]; constructor
  · rintro ⟨u, hu, rfl⟩; exact ⟨u ++ u.reverse, ⟨u, hu, rfl⟩, rfl⟩
  · rintro ⟨w, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, rfl⟩

/-! ### One-Counter DPDA (`REG ⊊ OneCounter ⊊ DCFL` & Cutoff Decidability) -/

/-- A one-counter deterministic PDA uses stack alphabet `Option Unit` (`none` bottom sentinel,
`some ()` unary counter token) and preserves the bottom-sentinel counter invariant on all steps. -/
def IsOneCounterPDA {T σ : Type} (M : PDA (T ⊕ Unit) σ (Option Unit)) : Prop :=
  M.IsDeterministic ∧ M.startStack = none ∧
  (∀ q aOpt q' pushed, (q', pushed) ∈ M.step q aOpt (some ()) → ∀ x ∈ pushed, x = some ()) ∧
  (∀ q aOpt q' pushed, (q', pushed) ∈ M.step q aOpt none →
    pushed = [] ∨ ∃ k : ℕ, pushed = List.replicate k (some ()) ++ [none])

/-- A language is a deterministic one-counter language (`IsOneCounterDCFL`) if it is accepted by
a finite-state `IsOneCounterPDA`. -/
def IsOneCounterDCFL {T : Type} (L : Language T) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (M : PDA (T ⊕ Unit) σ (Option Unit)),
    IsOneCounterPDA M ∧ M.accepts = (fun w : List T => endMarkerEncode w) '' L

/-- Every regular language is a deterministic one-counter language (`REG ⊆ OneCounter`). -/
theorem regular_subset_oneCounter {T : Type} {L : Language T} (hR : L.IsRegular) :
    IsOneCounterDCFL L := by
  classical
  rcases hR with ⟨Q, _, D, rfl⟩
  let M : PDA (T ⊕ Unit) Q (Option Unit) :=
    { start := D.start, startStack := none
      step := fun q aOpt top => match aOpt, top with
        | some (.inl a), none => {(D.step q a, [none])}
        | some (.inr ()), none => if q ∈ D.accept then {(q, [])} else ∅
        | _, _ => ∅ }
  have h1c : IsOneCounterPDA M := by
    refine ⟨⟨fun _ _ => by simp [M], fun q a top => ?_, fun _ _ h => by simp [M] at h⟩,
      rfl, fun _ _ _ _ hm => by cases ‹Option _› <;> simp [M] at hm, fun q aOpt q' pushed hm => ?_⟩
    · cases a with | inl _ => cases top <;> simp [M] | inr u => cases u; cases top with
        | some _ => simp [M] | none => dsimp only [M]; split_ifs <;> simp
    · cases aOpt with
      | none => simp [M] at hm
      | some tok => cases tok with
        | inl a => simp only [M, Finset.mem_singleton, Prod.mk.injEq] at hm; exact Or.inr ⟨0, hm.2⟩
        | inr u =>
            cases u; dsimp only [M] at hm; split_ifs at hm
            · simp only [Finset.mem_singleton, Prod.mk.injEq] at hm; exact Or.inl hm.2
            · exact False.elim (Finset.notMem_empty _ hm)
  have hrun : ∀ (w : List T) (q : Q),
      (∃ qf, PDADerives M ⟨q, endMarkerEncode w, [none]⟩ ⟨qf, [], []⟩) ↔ D.evalFrom q w ∈ D.accept := by
    intro w; induction w with
    | nil =>
        intro q; constructor
        · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n M).mp hder with ⟨m, hm⟩
          cases m with
          | zero => cases hm
          | succ m' => cases hm with | succ h1 _ => cases h1 with
            | epsilon hmE => simp [M] at hmE
            | consume hmC => dsimp only [M] at hmC; split_ifs at hmC with hacc; · exact hacc
                             · exact False.elim (Finset.notMem_empty _ hmC)
        · intro hacc
          have hacc' : q ∈ D.accept := hacc
          exact ⟨q, .single (by simpa [endMarkerEncode] using (PDAStep.consume (M := M) (q := q)
            (q' := q) (a := .inr ()) (w := []) (γ := none) (s := []) (pushed := [])
            (by dsimp only [M]; simp only [hacc', ↓reduceIte, Finset.mem_singleton])))⟩
    | cons a ws ih =>
        intro q; constructor
        · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n M).mp hder with ⟨m, hm⟩
          cases m with
          | zero => cases hm
          | succ m' => cases hm with | succ h1 hrem => cases h1 with
            | epsilon hmE => simp [M] at hmE
            | consume hmC =>
                simp only [M, Finset.mem_singleton, Prod.mk.injEq] at hmC; obtain ⟨rfl, rfl⟩ := hmC
                exact (ih (D.step q a)).mp ⟨qf, (pdaDerives_iff_exists_n M).mpr ⟨m', hrem⟩⟩
        · intro hacc
          rcases (ih (D.step q a)).mpr hacc with ⟨qf, drem⟩
          have hst : PDAStep M ⟨q, endMarkerEncode (a :: ws), [none]⟩
              ⟨D.step q a, endMarkerEncode ws, [none]⟩ := by
            simpa [endMarkerEncode] using (PDAStep.consume (M := M) (q := q) (q' := D.step q a)
              (a := .inl a) (w := endMarkerEncode ws) (γ := none) (s := []) (pushed := [none]) (by simp [M]))
          exact ⟨qf, .head hst drem⟩
  refine ⟨Q, inferInstance, M, h1c, ?_⟩
  ext z; constructor
  · rintro ⟨qf, hder⟩
    have hz : ∃ w : List T, z = endMarkerEncode w := by
      rcases (pdaDerives_iff_exists_n M).mp hder with ⟨m, hm⟩
      have aux : ∀ (m : ℕ) (q : Q) (inp : List (T ⊕ Unit)),
          PDADerivesN M m ⟨q, inp, [none]⟩ ⟨qf, [], []⟩ → ∃ w : List T, inp = endMarkerEncode w := by
        intro m; induction m with
        | zero => intro _ _ h0; cases h0
        | succ m' ih =>
            intro q inp hn; cases hn with | succ h1 hrem => cases h1 with
            | epsilon hmE => simp [M] at hmE
            | @consume _ q' tok ws _ _ pushed hmC =>
                cases tok with
                | inl a =>
                    simp only [M, Finset.mem_singleton, Prod.mk.injEq] at hmC; obtain ⟨rfl, rfl⟩ := hmC
                    rcases ih (D.step q a) ws hrem with ⟨w, rfl⟩; exact ⟨a :: w, rfl⟩
                | inr u =>
                    cases u; dsimp only [M] at hmC; split_ifs at hmC
                    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hmC; obtain ⟨rfl, rfl⟩ := hmC
                      cases m' with
                      | zero => cases hrem; exact ⟨[], rfl⟩
                      | succ _ => cases hrem with | succ h2 _ => exact False.elim (not_pdaStep_nil_stack h2)
                    · exact False.elim (Finset.notMem_empty _ hmC)
      exact aux m D.start z hm
    rcases hz with ⟨w, rfl⟩; exact ⟨w, (hrun w D.start).mp ⟨qf, hder⟩, rfl⟩
  · rintro ⟨w, hw, rfl⟩; exact (hrun w D.start).mpr hw

/-- Every deterministic one-counter language is a deterministic context-free language
(`OneCounter ⊆ DCFL`). -/
theorem oneCounter_subset_dcfl {T : Type} [Fintype T] {L : Language T} (h : IsOneCounterDCFL L) :
    IsDeterministicContextFree L := by
  classical
  rcases h with ⟨σ, _, M, h1c, hacc⟩
  exact ⟨σ, Option Unit, inferInstance, inferInstance, M, h1c.1,
    ⟨Finset.univ, fun _ _ _ hx => False.elim (hx (Finset.mem_univ _))⟩, hacc⟩

/-- Cutoff-certified decidability of `DPDA = M` equivalence for a one-counter DPDA `M`. -/
noncomputable def dpda_equiv_oneCounter_decidable_of_cutoff {T σ : Type} [Fintype T] [DecidableEq T]
    [Fintype σ] [DecidableEq σ] [ListEnum (T ⊕ Unit)] (K : KnuthDPDA T)
    (M : PDA (T ⊕ Unit) σ (Option Unit)) (h1c : IsOneCounterPDA M) (cutoff fuel : ℕ)
    (hNorm₁ : ∀ w : List (T ⊕ Unit), w.length ≤ cutoff →
      ∃ b, detFOGAcceptsBool (dpdaToDetFOG K) fuel (dpdaToDetFOG K).start w = some b)
    (hNorm₂ : ∀ w : List (T ⊕ Unit), w.length ≤ cutoff →
      ∃ b, detFOGAcceptsBool (dpdaToDetFOG (atlasToKnuthDPDA M)) fuel
        (dpdaToDetFOG (atlasToKnuthDPDA M)).start w = some b)
    (hCut : EqLv (dpdaToDetFOG K) (dpdaToDetFOG (atlasToKnuthDPDA M)) cutoff
        (dpdaToDetFOG K).start (dpdaToDetFOG (atlasToKnuthDPDA M)).start →
      (dpdaToDetFOG K).language = (dpdaToDetFOG (atlasToKnuthDPDA M)).language) :
    Decidable (K.language = { w : List T | endMarkerEncode w ∈ M.accepts }) := by
  have hlang : (atlasToKnuthDPDA M).language = { w : List T | endMarkerEncode w ∈ M.accepts } := by
    ext w; exact atlasToKnuthDPDA_accepts_iff M h1c.1 w
  exact @decidable_of_iff _ _
    (by rw [← hlang, dpda_equiv_iff_detFOG_equiv])
    (detFOG_equiv_decidable_of_cutoff (dpdaToDetFOG K) (dpdaToDetFOG (atlasToKnuthDPDA M))
      cutoff fuel hNorm₁ hNorm₂ hCut)

end StearnsValiantRegularityAndOneCounter


/-! ## Section 3: Valiant (1974) Finite-Turn DPDA (`doi:10.1016/s0019-9958(74)90839-0`) -/

section Valiant74FiniteTurnDPDA

open PNP.SenizerguesStirlingJancarDPDAEquivCore
  (DetFOG dpdaToDetFOG dpda_equiv_iff_detFOG_equiv detFOG_equiv_decidable_of_cutoff
   detFOGAcceptsBool EqLv ListEnum)

/-- Stack-motion direction for counting Valiant (1974) finite-turn reversals.
Generalizes `nielstron/langlib@54e073a8` `OneTurnDPDA` (`k = 1`) to arbitrary `k`-turn DPDAs. -/
inductive TurnDir where
  | pushing
  | popping
  deriving DecidableEq

/-- Update stack-motion direction and turn increment (`+1` only when transitioning from
`pushing` to a strict stack-height decrease). -/
def turnStep (d : TurnDir) (oldLen newLen : ℕ) : TurnDir × ℕ :=
  if newLen < oldLen then (.popping, if d = .pushing then 1 else 0)
  else if oldLen < newLen then (.pushing, 0)
  else (d, 0)

/-- Step-indexed PDA derivation counting the exact number of push-to-pop reversals (`t`). -/
inductive PDADerivesTurns {α σ Γ : Type} (M : PDA α σ Γ) :
    TurnDir → ℕ → PDAConfig α σ Γ → PDAConfig α σ Γ → Prop where
  | refl (d : TurnDir) (c : PDAConfig α σ Γ) : PDADerivesTurns M d 0 c c
  | head {d : TurnDir} {t : ℕ} {c₁ c₂ c₃ : PDAConfig α σ Γ}
      (hst : PDAStep M c₁ c₂)
      (hrest : PDADerivesTurns M (turnStep d c₁.stack.length c₂.stack.length).1 t c₂ c₃) :
      PDADerivesTurns M d ((turnStep d c₁.stack.length c₂.stack.length).2 + t) c₁ c₃

/-- A deterministic endmarker PDA is `k`-turn if every accepting computation makes at most `k`
push-to-pop reversals (`Valiant 1974`, generalizing `langlib` `OneTurnDPDA` at `k = 1`). -/
def IsKTurnDPDA {T σ Γ : Type} (k : ℕ) (M : PDA (T ⊕ Unit) σ Γ) : Prop :=
  M.IsDeterministic ∧
  ∀ w qf, PDADerives M ⟨M.start, w, [M.startStack]⟩ ⟨qf, [], []⟩ →
    ∃ t ≤ k, PDADerivesTurns M .pushing t ⟨M.start, w, [M.startStack]⟩ ⟨qf, [], []⟩

/-- A language is a deterministic `k`-turn context-free language (`IsKTurnDCFL k L`). -/
def IsKTurnDCFL {T : Type} (k : ℕ) (L : Language T) : Prop :=
  ∃ (σ Γ : Type) (_ : Fintype σ) (_ : Fintype Γ) (M : PDA (T ⊕ Unit) σ Γ),
    IsKTurnDPDA k M ∧ M.accepts = (fun w : List T => endMarkerEncode w) '' L

/-- Deterministic one-turn languages (`k = 1`, crediting and generalizing `langlib` `OneTurnDPDA`). -/
abbrev IsOneTurnDCFL {T : Type} (L : Language T) : Prop := IsKTurnDCFL 1 L

/-- Monotonicity of the `k`-turn DPDA hierarchy (`k₁ ≤ k₂ → k₁-turn ⊆ k₂-turn`). -/
theorem kTurn_mono {T : Type} {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) {L : Language T}
    (hL : IsKTurnDCFL k₁ L) : IsKTurnDCFL k₂ L := by
  rcases hL with ⟨σ, Γ, _, _, M, ⟨hdet, hturns⟩, hacc⟩
  exact ⟨σ, Γ, inferInstance, inferInstance, M,
    ⟨hdet, fun w qf hd => let ⟨t, ht, hdt⟩ := hturns w qf hd; ⟨t, le_trans ht h, hdt⟩⟩, hacc⟩

/-- Every `k`-turn deterministic context-free language lies in `IsDeterministicContextFree`. -/
theorem kTurn_subset_dcfl {T : Type} [Fintype T] {k : ℕ} {L : Language T}
    (hL : IsKTurnDCFL k L) : IsDeterministicContextFree L := by
  classical
  rcases hL with ⟨σ, Γ, _, _, M, ⟨hdet, _⟩, hacc⟩
  exact ⟨σ, Γ, inferInstance, inferInstance, M, hdet,
    ⟨Finset.univ, fun _ _ _ hx => False.elim (hx (Finset.mem_univ _))⟩, hacc⟩

/-- Canonical `k`-block witness language `L_kTurn k = { 0^{n_1} 1^{n_1} 2 ... 0^{n_k} 1^{n_k} 2 }`. -/
def L_kTurn : ℕ → Language (Fin 3)
  | 0 => { [] }
  | k + 1 => { w | ∃ n u, u ∈ L_kTurn k ∧ w = List.replicate n 0 ++ List.replicate n 1 ++ [2] ++ u }

/-- Explicit `k`-turn deterministic PDA recognizing `L_kTurn k`. -/
def kTurnPDA (k : ℕ) : PDA (Fin 3 ⊕ Unit) (Fin (k + 1) × Bool) (Option Unit) where
  start := (⟨k, Nat.lt_succ_self k⟩, false)
  startStack := none
  step st aOpt top := match h : st.1.1, st.2, aOpt, top with
    | 0, false, some (.inr ()), none => {((⟨0, Nat.zero_lt_succ k⟩, true), [])}
    | j + 1, false, some (.inl 0), none => {((⟨j + 1, by have := st.1.2; omega⟩, false), [some (), none])}
    | j + 1, false, some (.inl 0), some () => {((⟨j + 1, by have := st.1.2; omega⟩, false), [some (), some ()])}
    | j + 1, false, some (.inl 1), some () => {((⟨j + 1, by have := st.1.2; omega⟩, true), [])}
    | j + 1, false, some (.inl 2), none => {((⟨j, by have := st.1.2; omega⟩, false), [none])}
    | j + 1, true, some (.inl 1), some () => {((⟨j + 1, by have := st.1.2; omega⟩, true), [])}
    | j + 1, true, some (.inl 2), none => {((⟨j, by have := st.1.2; omega⟩, false), [none])}
    | _, _, _, _ => ∅

private theorem kTurnPDA_det (k : ℕ) : (kTurnPDA k).IsDeterministic := by
  refine ⟨fun st top => ?_, fun st a top => ?_, fun st top hne => ?_⟩
  · rcases st with ⟨⟨r, hr⟩, b⟩; cases r <;> cases b <;> simp [kTurnPDA]
  · rcases st with ⟨⟨r, hr⟩, b⟩; cases r with
    | zero => cases b <;> cases a with
      | inl x => fin_cases x <;> cases top <;> simp [kTurnPDA]
      | inr u => cases u; cases top <;> simp [kTurnPDA]
    | succ j => cases b <;> cases a with
      | inl x => fin_cases x <;> cases top <;> simp [kTurnPDA]
      | inr u => cases u; cases top <;> simp [kTurnPDA]
  · rcases st with ⟨⟨r, hr⟩, b⟩; cases r <;> cases b <;> simp [kTurnPDA] at hne

private theorem kTurnPDA_zero_iff (k : ℕ) (w : List (Fin 3 ⊕ Unit)) :
    (∃ qf, PDADerives (kTurnPDA k) ⟨(⟨0, Nat.zero_lt_succ k⟩, false), w, [none]⟩ ⟨qf, [], []⟩) ↔
    w = endMarkerEncode [] := by
  constructor
  · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n (kTurnPDA k)).mp hder with ⟨m, hm⟩
    cases m with
    | zero => cases hm
    | succ m' => cases hm with | succ h1 hrem => cases h1 with
      | epsilon hmE => simp [kTurnPDA] at hmE
      | @consume _ _ tok _ _ _ _ hmC => cases tok with
        | inl x => fin_cases x <;> simp [kTurnPDA] at hmC
        | inr u =>
            cases u; simp only [kTurnPDA, Finset.mem_singleton, Prod.mk.injEq] at hmC
            obtain ⟨rfl, rfl⟩ := hmC
            cases m' with
            | zero => cases hrem; rfl
            | succ _ => cases hrem with | succ h2 _ => exact False.elim (not_pdaStep_nil_stack h2)
  · rintro rfl
    exact ⟨(⟨0, Nat.zero_lt_succ k⟩, true), .single (by simpa [endMarkerEncode] using
      (PDAStep.consume (M := kTurnPDA k) (q := (⟨0, Nat.zero_lt_succ k⟩, false))
        (q' := (⟨0, Nat.zero_lt_succ k⟩, true)) (a := .inr ()) (w := []) (γ := none) (s := [])
        (pushed := []) (by simp [kTurnPDA])))⟩

private theorem kTurnPDA_zero_turns (k : ℕ) (d : TurnDir) (w : List (Fin 3 ⊕ Unit))
    (qf : Fin (k + 1) × Bool)
    (hd : PDADerives (kTurnPDA k) ⟨(⟨0, Nat.zero_lt_succ k⟩, false), w, [none]⟩ ⟨qf, [], []⟩) :
    ∃ t ≤ (if d = .pushing then 1 else 0),
      PDADerivesTurns (kTurnPDA k) d t ⟨(⟨0, Nat.zero_lt_succ k⟩, false), w, [none]⟩ ⟨qf, [], []⟩ := by
  rcases (pdaDerives_iff_exists_n (kTurnPDA k)).mp hd with ⟨m, hm⟩
  cases m with
  | zero => cases hm
  | succ m' => cases hm with | succ h1 hrem => cases h1 with
    | epsilon hmE => simp [kTurnPDA] at hmE
    | @consume _ _ tok _ _ _ _ hmC => cases tok with
      | inl x => fin_cases x <;> simp [kTurnPDA] at hmC
      | inr u =>
          cases u; simp only [kTurnPDA, Finset.mem_singleton, Prod.mk.injEq] at hmC
          obtain ⟨rfl, rfl⟩ := hmC
          cases m' with
          | succ _ => cases hrem with | succ h2 _ => exact False.elim (not_pdaStep_nil_stack h2)
          | zero =>
              cases hrem
              refine ⟨(turnStep d 1 0).2 + 0, by cases d <;> simp [turnStep],
                .head (PDAStep.consume (M := kTurnPDA k) (q := (⟨0, Nat.zero_lt_succ k⟩, false))
                  (q' := (⟨0, Nat.zero_lt_succ k⟩, true)) (a := .inr ()) (w := []) (γ := none) (s := [])
                  (pushed := []) (by simp [kTurnPDA])) (.refl _ _)⟩

private theorem kTurnPDA_block_spec (k : ℕ) :
    ∀ (r : ℕ) (hr : r ≤ k),
      (∀ w, (∃ qf, PDADerives (kTurnPDA k) ⟨(⟨r, by omega⟩, false), w, [none]⟩ ⟨qf, [], []⟩) ↔
        ∃ u ∈ L_kTurn r, w = endMarkerEncode u) ∧
      (∀ d w qf, PDADerives (kTurnPDA k) ⟨(⟨r, by omega⟩, false), w, [none]⟩ ⟨qf, [], []⟩ →
        (d = .popping → ∃ t ≤ r, PDADerivesTurns (kTurnPDA k) d t
          ⟨(⟨r, by omega⟩, false), w, [none]⟩ ⟨qf, [], []⟩) ∧
        (1 ≤ r → ∃ t ≤ r, PDADerivesTurns (kTurnPDA k) d t
          ⟨(⟨r, by omega⟩, false), w, [none]⟩ ⟨qf, [], []⟩)) := by
  intro r; induction r with
  | zero =>
      intro _
      refine ⟨fun w => by rw [kTurnPDA_zero_iff]; exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨u, hu, h⟩ => by
        obtain rfl : u = [] := hu; exact h⟩, fun d w qf hd =>
        ⟨fun hdpop => by subst hdpop; simpa using kTurnPDA_zero_turns k .popping w qf hd,
         fun h1 => by omega⟩⟩
  | succ j ih =>
      intro hr
      rcases ih (by omega) with ⟨ih_lang, ih_turns⟩
      have hpop : ∀ (n : ℕ) (w : List (Fin 3 ⊕ Unit)),
          ((∃ qf, PDADerives (kTurnPDA k) ⟨(⟨j + 1, by omega⟩, true), w,
              List.replicate n (some ()) ++ [none]⟩ ⟨qf, [], []⟩) ↔
            ∃ u ∈ L_kTurn j, w = endMarkerEncode (List.replicate n 1 ++ [2] ++ u)) ∧
          (∀ d qf, PDADerives (kTurnPDA k) ⟨(⟨j + 1, by omega⟩, true), w,
              List.replicate n (some ()) ++ [none]⟩ ⟨qf, [], []⟩ →
            ∃ t ≤ (if n = 0 ∧ d = .pushing then max j 1 else (if d = .pushing ∧ 1 ≤ n then 1 else 0) + j),
              PDADerivesTurns (kTurnPDA k) d t
                ⟨(⟨j + 1, by omega⟩, true), w, List.replicate n (some ()) ++ [none]⟩ ⟨qf, [], []⟩) := by
        intro n; induction n with
        | zero =>
            intro w; simp only [List.replicate_zero, List.nil_append]
            constructor
            · constructor
              · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n (kTurnPDA k)).mp hder with ⟨m, hm⟩
                cases m with
                | zero => cases hm
                | succ m' => cases hm with | succ h1 hrem => cases h1 with
                  | epsilon hmE => simp [kTurnPDA] at hmE
                  | @consume _ _ tok ws _ _ _ hmC => cases tok with
                    | inr u => cases u; simp [kTurnPDA] at hmC
                    | inl x =>
                        fin_cases x <;> simp [kTurnPDA] at hmC
                        obtain ⟨rfl, rfl⟩ := hmC
                        rcases (ih_lang ws).mp ⟨qf, (pdaDerives_iff_exists_n _).mpr ⟨m', hrem⟩⟩ with ⟨u, hu, rfl⟩
                        exact ⟨u, hu, rfl⟩
              · rintro ⟨u, hu, rfl⟩
                rcases (ih_lang (endMarkerEncode u)).mpr ⟨u, hu, rfl⟩ with ⟨qf, drem⟩
                have hst : PDAStep (kTurnPDA k) ⟨(⟨j + 1, by omega⟩, true), endMarkerEncode ([2] ++ u), [none]⟩
                    ⟨(⟨j, by omega⟩, false), endMarkerEncode u, [none]⟩ := by
                  simpa [endMarkerEncode] using (PDAStep.consume (M := kTurnPDA k)
                    (q := (⟨j + 1, by omega⟩, true)) (q' := (⟨j, by omega⟩, false))
                    (a := .inl 2) (w := endMarkerEncode u) (γ := none) (s := []) (pushed := [none])
                    (by simp [kTurnPDA]))
                exact ⟨qf, .head hst drem⟩
            · intro d qf hder; rcases (pdaDerives_iff_exists_n (kTurnPDA k)).mp hder with ⟨m, hm⟩
              cases m with
              | zero => cases hm
              | succ m' => cases hm with | succ h1 hrem => cases h1 with
                | epsilon hmE => simp [kTurnPDA] at hmE
                | @consume _ _ tok ws _ _ _ hmC => cases tok with
                  | inr u => cases u; simp [kTurnPDA] at hmC
                  | inl x =>
                      fin_cases x <;> simp [kTurnPDA] at hmC
                      obtain ⟨rfl, rfl⟩ := hmC
                      have hd' : PDADerives (kTurnPDA k) ⟨(⟨j, by omega⟩, false), ws, [none]⟩ ⟨qf, [], []⟩ :=
                        (pdaDerives_iff_exists_n _).mpr ⟨m', hrem⟩
                      have hstep2 : PDAStep (kTurnPDA k) ⟨(⟨j + 1, by omega⟩, true), Sum.inl 2 :: ws, [none]⟩
                          ⟨(⟨j, by omega⟩, false), ws, [none]⟩ :=
                        PDAStep.consume (M := kTurnPDA k) (q := (⟨j + 1, by omega⟩, true))
                          (q' := (⟨j, by omega⟩, false)) (a := .inl 2) (w := ws) (γ := none) (s := [])
                          (pushed := [none]) (by simp [kTurnPDA])
                      cases d with
                      | popping =>
                          rcases (ih_turns .popping ws qf hd').1 rfl with ⟨t, ht, hdt⟩
                          refine ⟨0 + t, by simp [ht], ?_⟩
                          simpa [turnStep] using PDADerivesTurns.head (d := .popping) hstep2 hdt
                      | pushing =>
                          cases j with
                          | zero =>
                              rcases kTurnPDA_zero_turns k .pushing ws qf hd' with ⟨t, ht, hdt⟩
                              refine ⟨0 + t, by simp at ht ⊢; omega, ?_⟩
                              simpa [turnStep] using PDADerivesTurns.head (d := .pushing) hstep2 hdt
                          | succ j' =>
                              rcases (ih_turns .pushing ws qf hd').2 (by omega) with ⟨t, ht, hdt⟩
                              refine ⟨0 + t, by simp; omega, ?_⟩
                              simpa [turnStep] using PDADerivesTurns.head (d := .pushing) hstep2 hdt
        | succ n' ihn =>
            intro w; constructor
            · constructor
              · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n (kTurnPDA k)).mp hder with ⟨m, hm⟩
                cases m with
                | zero => cases hm
                | succ m' => cases hm with | succ h1 hrem => cases h1 with
                  | epsilon hmE => simp [kTurnPDA] at hmE
                  | @consume _ _ tok ws _ _ _ hmC => cases tok with
                    | inr u => cases u; simp [kTurnPDA] at hmC
                    | inl x =>
                        fin_cases x <;> simp [kTurnPDA] at hmC
                        obtain ⟨rfl, rfl⟩ := hmC
                        rcases (ihn ws).1.mp ⟨qf, (pdaDerives_iff_exists_n _).mpr ⟨m', by simpa using hrem⟩⟩ with
                          ⟨u, hu, rfl⟩
                        exact ⟨u, hu, by simp [endMarkerEncode, List.replicate_succ]⟩
              · rintro ⟨u, hu, rfl⟩
                rcases (ihn (endMarkerEncode (List.replicate n' 1 ++ [2] ++ u))).1.mpr ⟨u, hu, rfl⟩ with ⟨qf, drem⟩
                have hst : PDAStep (kTurnPDA k)
                    ⟨(⟨j + 1, by omega⟩, true), endMarkerEncode (List.replicate (n' + 1) 1 ++ [2] ++ u),
                      List.replicate (n' + 1) (some ()) ++ [none]⟩
                    ⟨(⟨j + 1, by omega⟩, true), endMarkerEncode (List.replicate n' 1 ++ [2] ++ u),
                      List.replicate n' (some ()) ++ [none]⟩ := by
                  have hw1 : endMarkerEncode (List.replicate (n' + 1) (1 : Fin 3) ++ [2] ++ u) =
                      Sum.inl (1 : Fin 3) :: endMarkerEncode (List.replicate n' (1 : Fin 3) ++ [2] ++ u) := by
                    simp [endMarkerEncode, List.replicate_succ]
                  have hs1 : List.replicate (n' + 1) (some ()) ++ [none] =
                      some () :: (List.replicate n' (some ()) ++ [none]) := by simp [List.replicate_succ]
                  rw [hw1, hs1]
                  exact PDAStep.consume (M := kTurnPDA k) (q := (⟨j + 1, by omega⟩, true))
                    (q' := (⟨j + 1, by omega⟩, true)) (a := .inl 1)
                    (w := endMarkerEncode (List.replicate n' 1 ++ [2] ++ u)) (γ := some ())
                    (s := List.replicate n' (some ()) ++ [none]) (pushed := []) (by simp [kTurnPDA])
                exact ⟨qf, .head hst drem⟩
            · intro d qf hder; rcases (pdaDerives_iff_exists_n (kTurnPDA k)).mp hder with ⟨m, hm⟩
              cases m with
              | zero => cases hm
              | succ m' => cases hm with | succ h1 hrem => cases h1 with
                | epsilon hmE => simp [kTurnPDA] at hmE
                | @consume _ _ tok ws _ _ _ hmC => cases tok with
                  | inr u => cases u; simp [kTurnPDA] at hmC
                  | inl x =>
                      fin_cases x <;> simp [kTurnPDA] at hmC
                      obtain ⟨rfl, rfl⟩ := hmC
                      have hd' : PDADerives (kTurnPDA k) ⟨(⟨j + 1, by omega⟩, true), ws,
                          List.replicate n' (some ()) ++ [none]⟩ ⟨qf, [], []⟩ :=
                        (pdaDerives_iff_exists_n _).mpr ⟨m', by simpa using hrem⟩
                      rcases (ihn ws).2 .popping qf hd' with ⟨t, ht, hdt⟩
                      have hstep1 : PDAStep (kTurnPDA k)
                          ⟨(⟨j + 1, by omega⟩, true), Sum.inl 1 :: ws,
                            List.replicate (n' + 1) (some ()) ++ [none]⟩
                          ⟨(⟨j + 1, by omega⟩, true), ws, List.replicate n' (some ()) ++ [none]⟩ := by
                        simpa [List.replicate_succ] using (PDAStep.consume (M := kTurnPDA k)
                          (q := (⟨j + 1, by omega⟩, true)) (q' := (⟨j + 1, by omega⟩, true)) (a := .inl 1)
                          (w := ws) (γ := some ()) (s := List.replicate n' (some ()) ++ [none])
                          (pushed := []) (by simp [kTurnPDA]))
                      have hts : turnStep d (List.replicate (n' + 1) (some ()) ++ [none]).length
                          (List.replicate n' (some ()) ++ [none]).length =
                          (.popping, if d = .pushing then 1 else 0) := by
                        simp [turnStep]
                      have hdt' := PDADerivesTurns.head (d := d) hstep1 (by rw [hts]; exact hdt)
                      rw [hts] at hdt'
                      refine ⟨(if d = .pushing then 1 else 0) + t, ?_, hdt'⟩
                      cases d <;> simp at ht ⊢ <;> omega
      have hpush : ∀ (m : ℕ) (n : ℕ) (w : List (Fin 3 ⊕ Unit)) (qf : Fin (k + 1) × Bool),
          PDADerivesN (kTurnPDA k) m ⟨(⟨j + 1, by omega⟩, false), w,
            List.replicate n (some ()) ++ [none]⟩ ⟨qf, [], []⟩ →
          (∃ d0 u, u ∈ L_kTurn j ∧ w = endMarkerEncode (List.replicate d0 0 ++
              List.replicate (n + d0) 1 ++ [2] ++ u)) ∧
          (∀ d : TurnDir, ∃ t ≤ j + 1, PDADerivesTurns (kTurnPDA k) d t
            ⟨(⟨j + 1, by omega⟩, false), w, List.replicate n (some ()) ++ [none]⟩ ⟨qf, [], []⟩) := by
        intro m; induction m with
        | zero =>
            intro n w qf h0
            generalize hs0 : List.replicate n (some ()) ++ [none] = stk at h0
            cases h0; simp at hs0
        | succ m' ihm =>
            intro n w qf hm
            cases n with
            | zero =>
                simp only [List.replicate_zero, List.nil_append] at hm ⊢
                cases hm with | succ h1 hrem => cases h1 with
                | epsilon hmE => simp [kTurnPDA] at hmE
                | @consume _ _ tok ws _ _ _ hmC => cases tok with
                  | inr u => cases u; simp [kTurnPDA] at hmC
                  | inl x =>
                      fin_cases x <;> simp [kTurnPDA] at hmC
                      · obtain ⟨rfl, rfl⟩ := hmC
                        rcases ihm 1 ws qf hrem with ⟨⟨d0, u, hu, rfl⟩, htr⟩
                        refine ⟨⟨d0 + 1, u, hu, by simp [endMarkerEncode, List.replicate_succ, Nat.add_comm]⟩,
                          fun d => ?_⟩
                        rcases htr .pushing with ⟨t, ht, hdt⟩
                        have hst0 : PDAStep (kTurnPDA k) ⟨(⟨j + 1, by omega⟩, false),
                            Sum.inl 0 :: endMarkerEncode (List.replicate d0 0 ++ List.replicate (1 + d0) 1 ++ [2] ++ u),
                            [none]⟩
                            ⟨(⟨j + 1, by omega⟩, false),
                              endMarkerEncode (List.replicate d0 0 ++ List.replicate (1 + d0) 1 ++ [2] ++ u),
                              List.replicate 1 (some ()) ++ [none]⟩ :=
                          PDAStep.consume (M := kTurnPDA k) (q := (⟨j + 1, by omega⟩, false))
                            (q' := (⟨j + 1, by omega⟩, false)) (a := .inl 0) (γ := none) (s := [])
                            (pushed := [some (), none]) (by simp [kTurnPDA])
                        refine ⟨0 + t, by omega, ?_⟩
                        simpa [turnStep] using PDADerivesTurns.head (d := d) hst0 hdt
                      · obtain ⟨rfl, rfl⟩ := hmC
                        have hd' : PDADerives (kTurnPDA k) ⟨(⟨j, by omega⟩, false), ws, [none]⟩ ⟨qf, [], []⟩ :=
                          (pdaDerives_iff_exists_n _).mpr ⟨m', hrem⟩
                        rcases (ih_lang ws).mp ⟨qf, hd'⟩ with ⟨u, hu, rfl⟩
                        refine ⟨⟨0, u, hu, by simp [endMarkerEncode]⟩, fun d => ?_⟩
                        have hst2 : PDAStep (kTurnPDA k) ⟨(⟨j + 1, by omega⟩, false),
                            Sum.inl 2 :: endMarkerEncode u, [none]⟩
                            ⟨(⟨j, by omega⟩, false), endMarkerEncode u, [none]⟩ :=
                          PDAStep.consume (M := kTurnPDA k) (q := (⟨j + 1, by omega⟩, false))
                            (q' := (⟨j, by omega⟩, false)) (a := .inl 2) (γ := none) (s := [])
                            (pushed := [none]) (by simp [kTurnPDA])
                        cases d with
                        | popping =>
                            rcases (ih_turns .popping (endMarkerEncode u) qf hd').1 rfl with ⟨t, ht, hdt⟩
                            exact ⟨0 + t, by omega,
                              by simpa [turnStep] using PDADerivesTurns.head (d := .popping) hst2 hdt⟩
                        | pushing =>
                            cases j with
                            | zero =>
                                rcases kTurnPDA_zero_turns k .pushing (endMarkerEncode u) qf hd' with ⟨t, ht, hdt⟩
                                exact ⟨0 + t, by simp at ht; omega,
                                  by simpa [turnStep] using PDADerivesTurns.head (d := .pushing) hst2 hdt⟩
                            | succ j' =>
                                rcases (ih_turns .pushing (endMarkerEncode u) qf hd').2 (by omega) with ⟨t, ht, hdt⟩
                                exact ⟨0 + t, by omega,
                                  by simpa [turnStep] using PDADerivesTurns.head (d := .pushing) hst2 hdt⟩
            | succ n' =>
                simp only [List.replicate_succ, List.cons_append] at hm
                cases hm with | succ h1 hrem => cases h1 with
                | epsilon hmE => simp [kTurnPDA] at hmE
                | @consume _ _ tok ws _ _ _ hmC => cases tok with
                  | inr u => cases u; simp [kTurnPDA] at hmC
                  | inl x =>
                      fin_cases x <;> simp [kTurnPDA] at hmC
                      · obtain ⟨rfl, rfl⟩ := hmC
                        have hstk : some () :: some () :: (List.replicate n' (some ()) ++ [none]) =
                            List.replicate (n' + 2) (some ()) ++ [none] := by simp [List.replicate_succ]
                        rcases ihm (n' + 2) ws qf (hstk ▸ hrem) with ⟨⟨d0, u, hu, rfl⟩, htr⟩
                        refine ⟨⟨d0 + 1, u, hu, by
                          rw [show n' + 1 + (d0 + 1) = n' + 2 + d0 by omega]
                          simp [endMarkerEncode, List.replicate_succ]⟩, fun d => ?_⟩
                        rcases htr .pushing with ⟨t, ht, hdt⟩
                        have hst0 : PDAStep (kTurnPDA k)
                            ⟨(⟨j + 1, by omega⟩, false),
                              Sum.inl 0 :: endMarkerEncode (List.replicate d0 0 ++
                                List.replicate (n' + 2 + d0) 1 ++ [2] ++ u),
                              List.replicate (n' + 1) (some ()) ++ [none]⟩
                            ⟨(⟨j + 1, by omega⟩, false),
                              endMarkerEncode (List.replicate d0 0 ++ List.replicate (n' + 2 + d0) 1 ++ [2] ++ u),
                              List.replicate (n' + 2) (some ()) ++ [none]⟩ := by
                          rw [List.replicate_succ, List.cons_append, ← hstk]
                          exact PDAStep.consume (M := kTurnPDA k) (q := (⟨j + 1, by omega⟩, false))
                            (q' := (⟨j + 1, by omega⟩, false)) (a := .inl 0) (γ := some ())
                            (s := List.replicate n' (some ()) ++ [none]) (pushed := [some (), some ()])
                            (by simp [kTurnPDA])
                        have hts : turnStep d (List.replicate (n' + 1) (some ()) ++ [none]).length
                            (List.replicate (n' + 2) (some ()) ++ [none]).length = (.pushing, 0) := by
                          simp [turnStep]
                        have hdt' := PDADerivesTurns.head (d := d) hst0 (by rw [hts]; exact hdt)
                        rw [hts] at hdt'; exact ⟨0 + t, by omega, hdt'⟩
                      · obtain ⟨rfl, rfl⟩ := hmC
                        have hd' : PDADerives (kTurnPDA k) ⟨(⟨j + 1, by omega⟩, true), ws,
                            List.replicate n' (some ()) ++ [none]⟩ ⟨qf, [], []⟩ :=
                          (pdaDerives_iff_exists_n _).mpr ⟨m', by simpa using hrem⟩
                        rcases (hpop n' ws).1.mp ⟨qf, hd'⟩ with ⟨u, hu, rfl⟩
                        refine ⟨⟨0, u, hu, by simp [endMarkerEncode, List.replicate_succ]⟩, fun d => ?_⟩
                        rcases (hpop n' _).2 .popping qf hd' with ⟨t, ht, hdt⟩
                        have hst1 : PDAStep (kTurnPDA k)
                            ⟨(⟨j + 1, by omega⟩, false),
                              Sum.inl 1 :: endMarkerEncode (List.replicate n' 1 ++ [2] ++ u),
                              List.replicate (n' + 1) (some ()) ++ [none]⟩
                            ⟨(⟨j + 1, by omega⟩, true), endMarkerEncode (List.replicate n' 1 ++ [2] ++ u),
                              List.replicate n' (some ()) ++ [none]⟩ := by
                          have hs1 : List.replicate (n' + 1) (some ()) ++ [none] =
                              some () :: (List.replicate n' (some ()) ++ [none]) := by simp [List.replicate_succ]
                          rw [hs1]
                          exact PDAStep.consume (M := kTurnPDA k) (q := (⟨j + 1, by omega⟩, false))
                            (q' := (⟨j + 1, by omega⟩, true)) (a := .inl 1)
                            (w := endMarkerEncode (List.replicate n' 1 ++ [2] ++ u)) (γ := some ())
                            (s := List.replicate n' (some ()) ++ [none]) (pushed := []) (by simp [kTurnPDA])
                        have hts : turnStep d (List.replicate (n' + 1) (some ()) ++ [none]).length
                            (List.replicate n' (some ()) ++ [none]).length =
                            (.popping, if d = .pushing then 1 else 0) := by simp [turnStep]
                        have hdt' := PDADerivesTurns.head (d := d) hst1 (by rw [hts]; exact hdt)
                        rw [hts] at hdt'
                        refine ⟨(if d = .pushing then 1 else 0) + t, ?_, hdt'⟩
                        cases d <;> simp at ht ⊢ <;> omega
      have hpush_comp : ∀ (d0 n : ℕ) (u : List (Fin 3)), u ∈ L_kTurn j →
          ∃ qf, PDADerives (kTurnPDA k) ⟨(⟨j + 1, by omega⟩, false),
            endMarkerEncode (List.replicate d0 0 ++ List.replicate (n + d0) 1 ++ [2] ++ u),
            List.replicate n (some ()) ++ [none]⟩ ⟨qf, [], []⟩ := by
        intro d0; induction d0 with
        | zero =>
            intro n u hu; cases n with
            | zero =>
                rcases (ih_lang (endMarkerEncode u)).mpr ⟨u, hu, rfl⟩ with ⟨qf, drem⟩
                have hst2 : PDAStep (kTurnPDA k)
                    ⟨(⟨j + 1, by omega⟩, false), endMarkerEncode ([2] ++ u), [none]⟩
                    ⟨(⟨j, by omega⟩, false), endMarkerEncode u, [none]⟩ := by
                  simpa [endMarkerEncode] using (PDAStep.consume (M := kTurnPDA k)
                    (q := (⟨j + 1, by omega⟩, false)) (q' := (⟨j, by omega⟩, false))
                    (a := .inl 2) (w := endMarkerEncode u) (γ := none) (s := []) (pushed := [none])
                    (by simp [kTurnPDA]))
                exact ⟨qf, .head (by simpa using hst2) drem⟩
            | succ n' =>
                rcases (hpop n' (endMarkerEncode (List.replicate n' 1 ++ [2] ++ u))).1.mpr ⟨u, hu, rfl⟩ with
                  ⟨qf, drem⟩
                have hst1 : PDAStep (kTurnPDA k)
                    ⟨(⟨j + 1, by omega⟩, false),
                      endMarkerEncode (List.replicate (n' + 1) 1 ++ [2] ++ u),
                      List.replicate (n' + 1) (some ()) ++ [none]⟩
                    ⟨(⟨j + 1, by omega⟩, true), endMarkerEncode (List.replicate n' 1 ++ [2] ++ u),
                      List.replicate n' (some ()) ++ [none]⟩ := by
                  have hw1 : endMarkerEncode (List.replicate (n' + 1) (1 : Fin 3) ++ [2] ++ u) =
                      Sum.inl (1 : Fin 3) :: endMarkerEncode (List.replicate n' (1 : Fin 3) ++ [2] ++ u) := by
                    simp [endMarkerEncode, List.replicate_succ]
                  have hs1 : List.replicate (n' + 1) (some ()) ++ [none] =
                      some () :: (List.replicate n' (some ()) ++ [none]) := by simp [List.replicate_succ]
                  rw [hw1, hs1]
                  exact PDAStep.consume (M := kTurnPDA k) (q := (⟨j + 1, by omega⟩, false))
                    (q' := (⟨j + 1, by omega⟩, true)) (a := .inl 1)
                    (w := endMarkerEncode (List.replicate n' 1 ++ [2] ++ u)) (γ := some ())
                    (s := List.replicate n' (some ()) ++ [none]) (pushed := []) (by simp [kTurnPDA])
                exact ⟨qf, .head (by simpa using hst1) drem⟩
        | succ d0' ihd =>
            intro n u hu
            rcases ihd (n + 1) u hu with ⟨qf, drem⟩
            have hadd : n + (d0' + 1) = n + 1 + d0' := by omega
            have hw : endMarkerEncode (List.replicate (d0' + 1) (0 : Fin 3) ++
                  List.replicate (n + (d0' + 1)) (1 : Fin 3) ++ [2] ++ u) =
                Sum.inl (0 : Fin 3) :: endMarkerEncode (List.replicate d0' (0 : Fin 3) ++
                  List.replicate (n + 1 + d0') (1 : Fin 3) ++ [2] ++ u) := by
              rw [hadd]; simp [endMarkerEncode, List.replicate_succ]
            have hst0 : PDAStep (kTurnPDA k)
                ⟨(⟨j + 1, by omega⟩, false),
                  endMarkerEncode (List.replicate (d0' + 1) 0 ++ List.replicate (n + (d0' + 1)) 1 ++ [2] ++ u),
                  List.replicate n (some ()) ++ [none]⟩
                ⟨(⟨j + 1, by omega⟩, false),
                  endMarkerEncode (List.replicate d0' 0 ++ List.replicate (n + 1 + d0') 1 ++ [2] ++ u),
                  List.replicate (n + 1) (some ()) ++ [none]⟩ := by
              rw [hw]; cases n with
              | zero =>
                  exact PDAStep.consume (M := kTurnPDA k) (q := (⟨j + 1, by omega⟩, false))
                    (q' := (⟨j + 1, by omega⟩, false)) (a := .inl 0) (γ := none) (s := [])
                    (pushed := [some (), none]) (by simp [kTurnPDA])
              | succ n' =>
                  have h1 : List.replicate (n' + 1) (some ()) ++ [none] =
                      some () :: (List.replicate n' (some ()) ++ [none]) := by simp [List.replicate_succ]
                  have h2 : List.replicate (n' + 1 + 1) (some ()) ++ [none] =
                      [some (), some ()] ++ (List.replicate n' (some ()) ++ [none]) := by simp [List.replicate_succ]
                  rw [h1, h2]
                  exact PDAStep.consume (M := kTurnPDA k) (q := (⟨j + 1, by omega⟩, false))
                    (q' := (⟨j + 1, by omega⟩, false)) (a := .inl 0) (γ := some ())
                    (s := List.replicate n' (some ()) ++ [none]) (pushed := [some (), some ()]) (by simp [kTurnPDA])
            exact ⟨qf, .head hst0 drem⟩
      constructor
      · intro w; constructor
        · rintro ⟨qf, hder⟩; rcases (pdaDerives_iff_exists_n (kTurnPDA k)).mp hder with ⟨m, hm⟩
          rcases (hpush m 0 w qf hm).1 with ⟨d0, u, hu, hweq⟩
          exact ⟨List.replicate d0 0 ++ List.replicate d0 1 ++ [2] ++ u, ⟨d0, u, hu, rfl⟩, by simpa using hweq⟩
        · rintro ⟨w', ⟨d0, u, hu, rfl⟩, rfl⟩
          simpa using hpush_comp d0 0 u hu
      · intro d w qf hd
        rcases (pdaDerives_iff_exists_n (kTurnPDA k)).mp hd with ⟨m, hm⟩
        have htr := (hpush m 0 w qf hm).2 d
        exact ⟨fun _ => htr, fun _ => htr⟩

/-- Every `L_kTurn k` (`k ≥ 1`) is a `k`-turn deterministic context-free language. -/
theorem L_kTurn_isKTurnDCFL (k : ℕ) (hk : 1 ≤ k) : IsKTurnDCFL k (L_kTurn k) := by
  rcases kTurnPDA_block_spec k k (le_refl k) with ⟨hlang, hturns⟩
  refine ⟨Fin (k + 1) × Bool, Option Unit, inferInstance, inferInstance, kTurnPDA k,
    ⟨kTurnPDA_det k, fun w qf hd => (hturns .pushing w qf hd).2 hk⟩, ?_⟩
  ext z; change (∃ qf, PDADerives (kTurnPDA k) ⟨(⟨k, Nat.lt_succ_self k⟩, false), z, [none]⟩ ⟨qf, [], []⟩) ↔ _
  rw [hlang]; exact ⟨fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩, fun ⟨u, hu, h⟩ => ⟨u, hu, h.symm⟩⟩

/-- Strict separation `REG ⊊ 1-turn DCFL`: `L_kTurn 1` is one-turn deterministic context-free
and not regular. -/
theorem L_kTurn_one_not_regular : IsOneTurnDCFL (L_kTurn 1) ∧ ¬ (L_kTurn 1).IsRegular := by
  refine ⟨L_kTurn_isKTurnDCFL 1 (le_refl 1), ?_⟩
  rintro ⟨Q, _, D, hD⟩
  let f : Fin (Fintype.card Q + 1) → Q := fun i => D.eval (List.replicate i.1 (0 : Fin 3))
  have hinj : Function.Injective f := by
    intro i j hij; by_contra hne
    have h1 : D.eval (List.replicate i.1 (0 : Fin 3) ++ (List.replicate i.1 1 ++ [2])) ∈ D.accept := by
      change List.replicate i.1 0 ++ (List.replicate i.1 1 ++ [2]) ∈ D.accepts
      rw [hD]; exact ⟨i.1, [], rfl, by simp [List.append_assoc]⟩
    rw [DFA.eval, DFA.evalFrom_of_append] at h1
    have h2 : List.replicate j.1 (0 : Fin 3) ++ (List.replicate i.1 1 ++ [2]) ∈ D.accepts := by
      change D.eval (List.replicate j.1 0 ++ (List.replicate i.1 1 ++ [2])) ∈ D.accept
      rw [DFA.eval, DFA.evalFrom_of_append]; change D.evalFrom (f j) _ ∈ D.accept
      rw [← hij]; exact h1
    rw [hD] at h2; rcases h2 with ⟨n, u, hu, heq⟩; obtain rfl : u = [] := hu
    have hc0 := congrArg (List.count (0 : Fin 3)) heq
    have hc1 := congrArg (List.count (1 : Fin 3)) heq
    simp [List.count_replicate] at hc0 hc1
    exact hne (Fin.ext (by omega))
  have hle := Fintype.card_le_of_injective f hinj
  simp at hle

/-- Cutoff-certified decidability of finite-turn DPDA equivalence (`Valiant 1974`,
`doi:10.1016/s0019-9958(74)90839-0`), via `atlasToKnuthDPDA` and `detFOG_equiv_decidable_of_cutoff`. -/
noncomputable def kTurn_equiv_decidable_of_cutoff {T σ₁ Γ₁ σ₂ Γ₂ : Type}
    [Fintype T] [DecidableEq T] [Fintype σ₁] [DecidableEq σ₁] [Fintype Γ₁] [DecidableEq Γ₁]
    [Fintype σ₂] [DecidableEq σ₂] [Fintype Γ₂] [DecidableEq Γ₂] [ListEnum (T ⊕ Unit)]
    {k₁ k₂ : ℕ} (M₁ : PDA (T ⊕ Unit) σ₁ Γ₁) (M₂ : PDA (T ⊕ Unit) σ₂ Γ₂)
    (h1 : IsKTurnDPDA k₁ M₁) (h2 : IsKTurnDPDA k₂ M₂) (cutoff fuel : ℕ)
    (hNorm₁ : ∀ w : List (T ⊕ Unit), w.length ≤ cutoff →
      ∃ b, detFOGAcceptsBool (dpdaToDetFOG (atlasToKnuthDPDA M₁)) fuel
        (dpdaToDetFOG (atlasToKnuthDPDA M₁)).start w = some b)
    (hNorm₂ : ∀ w : List (T ⊕ Unit), w.length ≤ cutoff →
      ∃ b, detFOGAcceptsBool (dpdaToDetFOG (atlasToKnuthDPDA M₂)) fuel
        (dpdaToDetFOG (atlasToKnuthDPDA M₂)).start w = some b)
    (hCut : EqLv (dpdaToDetFOG (atlasToKnuthDPDA M₁)) (dpdaToDetFOG (atlasToKnuthDPDA M₂)) cutoff
        (dpdaToDetFOG (atlasToKnuthDPDA M₁)).start (dpdaToDetFOG (atlasToKnuthDPDA M₂)).start →
      (dpdaToDetFOG (atlasToKnuthDPDA M₁)).language =
        (dpdaToDetFOG (atlasToKnuthDPDA M₂)).language) :
    Decidable ({ w : List T | endMarkerEncode w ∈ M₁.accepts } =
      { w : List T | endMarkerEncode w ∈ M₂.accepts }) := by
  have hl1 : (atlasToKnuthDPDA M₁).language = { w : List T | endMarkerEncode w ∈ M₁.accepts } := by
    ext w; exact atlasToKnuthDPDA_accepts_iff M₁ h1.1 w
  have hl2 : (atlasToKnuthDPDA M₂).language = { w : List T | endMarkerEncode w ∈ M₂.accepts } := by
    ext w; exact atlasToKnuthDPDA_accepts_iff M₂ h2.1 w
  exact @decidable_of_iff _ _
    (by rw [← hl1, ← hl2, dpda_equiv_iff_detFOG_equiv])
    (detFOG_equiv_decidable_of_cutoff (dpdaToDetFOG (atlasToKnuthDPDA M₁))
      (dpdaToDetFOG (atlasToKnuthDPDA M₂)) cutoff fuel hNorm₁ hNorm₂ hCut)

end Valiant74FiniteTurnDPDA


/-! ## Section 4: Harrison–Havel (1973) Strict Deterministic Grammars (`doi:10.1016/s0022-0000(73)80008-x`) -/

section HarrisonHavel73StrictDeterministic

/-- A Harrison–Havel (1973) strict deterministic partition on grammar `G` partitions all grammar
symbols into blocks `P` such that all terminals share one block disjoint from nonterminals, and
any two productions from the same nonterminal block sharing a RHS prefix `α` either continue in
the same block or terminate together with the same LHS nonterminal. -/
structure StrictDetPartition {N T : Type} (G : LRGrammar N T) (P : Type) where
  -- Partition map assigning each grammar symbol to its block.
  part : Sym N T → P
  -- All terminals belong to a single common block.
  tm_same : ∀ t₁ t₂ : T, part (.tm t₁) = part (.tm t₂)
  -- No terminal shares a block with any nonterminal.
  tm_ne_nt : ∀ (t : T) (A : N), part (.tm t) ≠ part (.nt A)
  -- Strict determinism along common RHS prefixes within every nonterminal block.
  det_step : ∀ {p₁ p₂ : ProdRule N T}, p₁ ∈ G.prods → p₂ ∈ G.prods →
    part (.nt p₁.lhs) = part (.nt p₂.lhs) →
    ∀ (α β₁ β₂ : List (Sym N T)), p₁.rhs = α ++ β₁ → p₂.rhs = α ++ β₂ →
      (∀ (X₁ X₂ : Sym N T) (r₁ r₂ : List (Sym N T)),
        β₁ = X₁ :: r₁ → β₂ = X₂ :: r₂ → part X₁ = part X₂) ∧
      (β₁ = [] → β₂ = [] ∧ p₁.lhs = p₂.lhs)

/-- A grammar `G` is strict deterministic if it admits a `StrictDetPartition`. -/
def IsStrictDetGrammar {N T : Type} (G : LRGrammar N T) : Prop :=
  ∃ (P : Type), Nonempty (StrictDetPartition G P)

/-- A language is strict deterministic (`IsStrictDetLanguage`) if generated by a strict
deterministic grammar. -/
def IsStrictDetLanguage {T : Type} (L : Language T) : Prop :=
  ∃ (N : Type) (G : LRGrammar N T), IsStrictDetGrammar G ∧ language G = L

/-- A language is an empty-stack deterministic context-free language (`IsEmptyStackDCFL`) if it is
accepted by a finite-state, finitely supported deterministic `PDA` by empty stack without an
endmarker. -/
def IsEmptyStackDCFL {T : Type} (L : Language T) : Prop :=
  ∃ (σ Γ : Type) (_ : Fintype σ) (_ : Fintype Γ) (M : PDA T σ Γ),
    M.IsDeterministic ∧ (∃ T₀ : Finset T, ∀ p a γ, a ∉ T₀ → M.step p (some a) γ = ∅) ∧
    M.accepts = L

/-- Leftmost derivation explicitly recording the sequence of applied productions (`trace`). -/
inductive LeftmostTrace {N T : Type} (G : LRGrammar N T) :
    List (ProdRule N T) → List (Sym N T) → List (Sym N T) → Prop where
  | refl (s : List (Sym N T)) : LeftmostTrace G [] s s
  | cons {pre : List T} {p : ProdRule N T} {suf s₂ : List (Sym N T)} {tr : List (ProdRule N T)}
      (hp : p ∈ G.prods)
      (hrest : LeftmostTrace G tr (ofTerminals pre ++ p.rhs ++ suf) s₂) :
      LeftmostTrace G (p :: tr) (ofTerminals pre ++ [.nt p.lhs] ++ suf) s₂

private theorem leftmostTrace_of_leftmostDeriv {N T : Type} {G : LRGrammar N T}
    {s₁ s₂ : List (Sym N T)} (hd : LeftmostDeriv G s₁ s₂) :
    ∃ tr, LeftmostTrace G tr s₁ s₂ := by
  induction hd using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[], .refl _⟩
  | head hst _ ih =>
      rcases hst with ⟨pre, p, suf, hp, rfl, rfl⟩
      rcases ih with ⟨tr, htr⟩; exact ⟨p :: tr, .cons hp htr⟩

private theorem leftmostTrace_to_deriv {N T : Type} {G : LRGrammar N T}
    {tr : List (ProdRule N T)} {s₁ s₂ : List (Sym N T)} (ht : LeftmostTrace G tr s₁ s₂) :
    LeftmostDeriv G s₁ s₂ := by
  induction ht with
  | refl _ => exact .refl
  | cons hp _ ih => exact .head ⟨_, _, _, hp, rfl, rfl⟩ ih

private theorem leftmostTrace_ofTerminals_eq {N T : Type} {G : LRGrammar N T}
    {tr : List (ProdRule N T)} {w : List T} {s : List (Sym N T)}
    (ht : LeftmostTrace G tr (ofTerminals w) s) : tr = [] ∧ s = ofTerminals w := by
  generalize hs0 : ofTerminals (N := N) w = s0 at ht
  cases ht with
  | refl _ => exact ⟨rfl, rfl⟩
  | @cons pre p suf _ _ _ _ =>
      exact False.elim (not_nt_mem_ofTerminals p.lhs w (by rw [hs0]; simp))

private theorem leftmostTrace_split_append {N T : Type} {G : LRGrammar N T} :
    ∀ {tr : List (ProdRule N T)} {α β : List (Sym N T)} {w : List T},
      LeftmostTrace G tr (α ++ β) (ofTerminals w) →
      ∃ tr₁ tr₂ w₁ w₂, tr = tr₁ ++ tr₂ ∧ w = w₁ ++ w₂ ∧
        LeftmostTrace G tr₁ α (ofTerminals w₁) ∧ LeftmostTrace G tr₂ β (ofTerminals w₂) := by
  intro tr; induction tr with
  | nil =>
      intro α β w ht
      generalize hs1 : α ++ β = s1 at ht
      cases ht
      have hall : ∀ s ∈ α ++ β, ∃ t : T, s = .tm t := fun s hs => by
        rw [hs1] at hs; rcases List.mem_map.mp hs with ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
      rcases all_tm_eq_ofTerminals α (fun s hs => hall s (List.mem_append_left _ hs)) with ⟨w₁, rfl⟩
      rcases all_tm_eq_ofTerminals β (fun s hs => hall s (List.mem_append_right _ hs)) with ⟨w₂, rfl⟩
      rw [← ofTerminals_append] at hs1
      exact ⟨[], [], w₁, w₂, rfl, ofTerminals_injective hs1.symm, .refl _, .refl _⟩
  | cons p tr' ih =>
      intro α β w ht
      generalize htr0 : p :: tr' = tr0 at ht
      generalize hs1 : α ++ β = s1 at ht
      cases ht with
      | refl _ => cases htr0
      | @cons pre p0 suf s₂ tr1 hp hrest =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj htr0
          by_cases hlen : pre.length < α.length
          · have hpre : α.take pre.length = ofTerminals pre := by
              have htk := congrArg (List.take pre.length) hs1
              rw [List.take_append_of_le_length (le_of_lt hlen), List.append_assoc,
                List.take_left' (ofTerminals_length pre)] at htk
              exact htk
            have hdrop := congrArg (List.drop pre.length) hs1
            rw [List.drop_append_of_le_length (le_of_lt hlen), List.append_assoc,
              List.drop_left' (ofTerminals_length pre)] at hdrop
            cases hdα : α.drop pre.length with
            | nil => have := congrArg List.length hdα; simp at this; omega
            | cons x xs =>
                rw [hdα, List.cons_append, List.cons_append, List.cons.injEq] at hdrop
                obtain ⟨rfl, hsuf⟩ := hdrop
                have hα : α = ofTerminals pre ++ [.nt p.lhs] ++ xs := by
                  have hre := List.take_append_drop pre.length α
                  rw [hpre, hdα] at hre; simpa [List.append_assoc] using hre.symm
                subst hsuf
                have hrest' : LeftmostTrace G tr' ((ofTerminals pre ++ p.rhs ++ xs) ++ β) (ofTerminals w) := by
                  simpa [List.append_assoc] using hrest
                rcases ih hrest' with ⟨tr₁, tr₂, w₁, w₂, rfl, rfl, dt1, dt2⟩
                exact ⟨p :: tr₁, tr₂, w₁, w₂, rfl, rfl, hα ▸ .cons hp dt1, dt2⟩
          · have hge : α.length ≤ pre.length := Nat.le_of_not_gt hlen
            have hαeq : α = ofTerminals (pre.take α.length) := by
              have htk := congrArg (List.take α.length) hs1
              rw [List.take_left, List.append_assoc,
                List.take_append_of_le_length (by rw [ofTerminals_length]; exact hge)] at htk
              simpa [ofTerminals, List.map_take] using htk
            have hdrop := congrArg (List.drop α.length) hs1
            rw [List.drop_left, List.append_assoc,
              List.drop_append_of_le_length (by rw [ofTerminals_length]; exact hge)] at hdrop
            have hβeq : β = ofTerminals (pre.drop α.length) ++ [.nt p.lhs] ++ suf := by
              simpa [ofTerminals, List.map_drop, List.append_assoc] using hdrop
            have hrew : ofTerminals pre ++ p.rhs ++ suf =
                α ++ (ofTerminals (pre.drop α.length) ++ p.rhs ++ suf) := by
              have hp0 : ofTerminals (N := N) pre = α ++ ofTerminals (pre.drop α.length) := by
                calc ofTerminals (N := N) pre
                    = ofTerminals (pre.take α.length ++ pre.drop α.length) := by rw [List.take_append_drop]
                  _ = ofTerminals (pre.take α.length) ++ ofTerminals (pre.drop α.length) := ofTerminals_append _ _
                  _ = α ++ ofTerminals (pre.drop α.length) := by rw [← hαeq]
              simp only [hp0, List.append_assoc]
            rcases ih (hrew ▸ hrest) with ⟨tr₁, tr₂, w₁, w₂, rfl, rfl, dt1, dt2⟩
            have htr1 : tr₁ = [] := (leftmostTrace_ofTerminals_eq (hαeq ▸ dt1)).1
            subst htr1
            exact ⟨[], p :: tr₂, w₁, w₂, rfl, rfl, dt1, hβeq ▸ .cons hp dt2⟩

private theorem strictDet_block_prefix_and_trace_unique {N T P : Type} {G : LRGrammar N T}
    (π : StrictDetPartition G P) :
    ∀ (m : ℕ) {A₁ A₂ : N} {tr₁ tr₂ : List (ProdRule N T)} {w₁ w₂ r : List T},
      tr₁.length + tr₂.length ≤ m →
      π.part (.nt A₁) = π.part (.nt A₂) →
      LeftmostTrace G tr₁ [.nt A₁] (ofTerminals w₁) →
      LeftmostTrace G tr₂ [.nt A₂] (ofTerminals w₂) →
      w₂ = w₁ ++ r →
      r = [] ∧ A₁ = A₂ ∧ tr₁ = tr₂ := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
      intro A₁ A₂ tr₁ tr₂ w₁ w₂ r hlen hpart ht1 ht2 hpref
      generalize hs1 : ([Sym.nt A₁] : List (Sym N T)) = s1 at ht1
      cases ht1 with
      | refl _ => exact False.elim (not_nt_mem_ofTerminals A₁ w₁ (by rw [← hs1]; simp))
      | @cons pre1 p1 suf1 _ tr1' hp1 hrest1 =>
          have hpre1 : pre1 = [] := by
            cases pre1 with | nil => rfl | cons t _ => have := congrArg List.head? hs1; simp [ofTerminals] at this
          subst hpre1
          have h1' : p1.lhs = A₁ ∧ suf1 = [] := by simpa [ofTerminals] using hs1.symm
          obtain ⟨hA1, rfl⟩ := h1'
          generalize hs2 : ([Sym.nt A₂] : List (Sym N T)) = s2 at ht2
          cases ht2 with
          | refl _ => exact False.elim (not_nt_mem_ofTerminals A₂ w₂ (by rw [← hs2]; simp))
          | @cons pre2 p2 suf2 _ tr2' hp2 hrest2 =>
              have hpre2 : pre2 = [] := by
                cases pre2 with | nil => rfl | cons t _ => have := congrArg List.head? hs2; simp [ofTerminals] at this
              subst hpre2
              have h2' : p2.lhs = A₂ ∧ suf2 = [] := by simpa [ofTerminals] using hs2.symm
              obtain ⟨hA2, rfl⟩ := h2'
              have hpartp : π.part (.nt p1.lhs) = π.part (.nt p2.lhs) := by rw [hA1, hA2]; exact hpart
              have hd1 : LeftmostTrace G tr1' p1.rhs (ofTerminals w₁) := by simpa [ofTerminals] using hrest1
              have hd2 : LeftmostTrace G tr2' p2.rhs (ofTerminals w₂) := by simpa [ofTerminals] using hrest2
              have hwalk : ∀ (β₁ β₂ α : List (Sym N T)) (t1 t2 : List (ProdRule N T)) (v₁ v₂ : List T),
                  p1.rhs = α ++ β₁ → p2.rhs = α ++ β₂ →
                  t1.length + t2.length < m →
                  LeftmostTrace G t1 β₁ (ofTerminals v₁) → LeftmostTrace G t2 β₂ (ofTerminals v₂) →
                  v₂ = v₁ ++ r → r = [] ∧ p1 = p2 ∧ t1 = t2 := by
                intro β₁; induction β₁ with
                | nil =>
                    intro β₂ α t1 t2 v₁ v₂ h1e h2e _ d1 d2 hv
                    obtain ⟨rfl, hpl⟩ := (π.det_step hp1 hp2 hpartp α [] β₂ h1e h2e).2 rfl
                    obtain ⟨rfl, hv1⟩ := leftmostTrace_ofTerminals_eq (w := []) (by simpa [ofTerminals] using d1)
                    obtain ⟨rfl, hv2⟩ := leftmostTrace_ofTerminals_eq (w := []) (by simpa [ofTerminals] using d2)
                    have hw1 : v₁ = [] := ofTerminals_injective hv1
                    have hw2 : v₂ = [] := ofTerminals_injective hv2
                    have hpeq : p1 = p2 := by cases p1; cases p2; simp_all
                    subst hw1; subst hw2; exact ⟨by simpa using hv.symm, hpeq, rfl⟩
                | cons X₁ rest₁ ihβ =>
                    intro β₂ α t1 t2 v₁ v₂ h1e h2e hlt d1 d2 hv
                    cases β₂ with
                    | nil =>
                        obtain ⟨hcon, _⟩ := (π.det_step hp2 hp1 hpartp.symm α [] (X₁ :: rest₁) h2e h1e).2 rfl
                        cases hcon
                    | cons X₂ rest₂ =>
                        have hpx : π.part X₁ = π.part X₂ :=
                          (π.det_step hp1 hp2 hpartp α (X₁ :: rest₁) (X₂ :: rest₂) h1e h2e).1
                            X₁ X₂ rest₁ rest₂ rfl rfl
                        rcases leftmostTrace_split_append (α := [X₁]) (β := rest₁) d1 with
                          ⟨t1a, t1b, u₁, s₁, rfl, rfl, dt1a, dt1b⟩
                        rcases leftmostTrace_split_append (α := [X₂]) (β := rest₂) d2 with
                          ⟨t2a, t2b, u₂, s₂, rfl, rfl, dt2a, dt2b⟩
                        cases X₁ with
                        | tm c₁ =>
                            cases X₂ with
                            | nt B₂ => exact False.elim (π.tm_ne_nt c₁ B₂ hpx)
                            | tm c₂ =>
                                obtain ⟨rfl, hu1⟩ := leftmostTrace_ofTerminals_eq (w := [c₁]) dt1a
                                obtain ⟨rfl, hu2⟩ := leftmostTrace_ofTerminals_eq (w := [c₂]) dt2a
                                obtain rfl : u₁ = [c₁] := ofTerminals_injective hu1
                                obtain rfl : u₂ = [c₂] := ofTerminals_injective hu2
                                simp only [List.cons_append, List.cons.injEq] at hv
                                obtain ⟨rfl, hs2⟩ := hv
                                have h1' : p1.rhs = (α ++ [.tm c₂]) ++ rest₁ := by simp [h1e, List.append_assoc]
                                have h2' : p2.rhs = (α ++ [.tm c₂]) ++ rest₂ := by simp [h2e, List.append_assoc]
                                rcases ihβ rest₂ (α ++ [.tm c₂]) t1b t2b s₁ s₂ h1' h2'
                                  (by simp at hlt; omega) dt1b dt2b hs2 with ⟨rfl, hpeq, rfl⟩
                                exact ⟨rfl, hpeq, rfl⟩
                        | nt B₁ =>
                            cases X₂ with
                            | tm c₂ => exact False.elim (π.tm_ne_nt c₂ B₁ hpx.symm)
                            | nt B₂ =>
                                have hcmp : (∃ r', u₂ = u₁ ++ r') ∨ (∃ r', u₁ = u₂ ++ r') := by
                                  have hEq : u₂ ++ s₂ = u₁ ++ (s₁ ++ r) := by simpa [List.append_assoc] using hv
                                  by_cases hle : u₁.length ≤ u₂.length
                                  · left; refine ⟨u₂.drop u₁.length, ?_⟩
                                    have htk := congrArg (List.take u₁.length) hEq
                                    rw [List.take_append_of_le_length hle, List.take_left] at htk
                                    conv_lhs => rw [← List.take_append_drop u₁.length u₂, htk]
                                  · right; refine ⟨u₁.drop u₂.length, ?_⟩
                                    have htk := congrArg (List.take u₂.length) hEq
                                    rw [List.take_left, List.take_append_of_le_length (by omega)] at htk
                                    conv_lhs => rw [← List.take_append_drop u₂.length u₁, ← htk]
                                have hu_eq : u₁ = u₂ ∧ B₁ = B₂ ∧ t1a = t2a := by
                                  rcases hcmp with ⟨r', hr'⟩ | ⟨r', hr'⟩
                                  · rcases ih (t1a.length + t2a.length) (by simp at hlt; omega)
                                      (le_refl _) hpx dt1a dt2a hr' with ⟨rfl, rfl, rfl⟩
                                    exact ⟨by simpa using hr'.symm, rfl, rfl⟩
                                  · rcases ih (t2a.length + t1a.length) (by simp at hlt; omega)
                                      (le_refl _) hpx.symm dt2a dt1a hr' with ⟨rfl, rfl, rfl⟩
                                    exact ⟨by simpa using hr', rfl, rfl⟩
                                obtain ⟨rfl, rfl, rfl⟩ := hu_eq
                                have hs2 : s₂ = s₁ ++ r := by simpa [List.append_assoc] using hv
                                have h1' : p1.rhs = (α ++ [.nt B₁]) ++ rest₁ := by simp [h1e, List.append_assoc]
                                have h2' : p2.rhs = (α ++ [.nt B₁]) ++ rest₂ := by simp [h2e, List.append_assoc]
                                rcases ihβ rest₂ (α ++ [.nt B₁]) t1b t2b s₁ s₂ h1' h2'
                                  (by simp at hlt; omega) dt1b dt2b hs2 with ⟨rfl, hpeq, rfl⟩
                                exact ⟨rfl, hpeq, rfl⟩
              rcases hwalk p1.rhs p2.rhs [] tr1' tr2' w₁ w₂ rfl rfl (by simp at hlen; omega) hd1 hd2 hpref with
                ⟨rfl, rfl, rfl⟩
              subst hA1; subst hA2; exact ⟨rfl, rfl, rfl⟩

/-- Harrison–Havel (1973, Theorem 2.1(i)): every strict deterministic language is prefix-free. -/
theorem strictDet_prefix_free {N T : Type} {G : LRGrammar N T} (hG : IsStrictDetGrammar G)
    {w₁ r : List T} (hw₁ : w₁ ∈ language G) (hw₂ : w₁ ++ r ∈ language G) : r = [] := by
  rcases hG with ⟨P, ⟨π⟩⟩
  rcases leftmostTrace_of_leftmostDeriv (rightmostDeriv_to_leftmostDeriv hw₁) with ⟨tr₁, ht₁⟩
  rcases leftmostTrace_of_leftmostDeriv (rightmostDeriv_to_leftmostDeriv hw₂) with ⟨tr₂, ht₂⟩
  exact (strictDet_block_prefix_and_trace_unique π (tr₁.length + tr₂.length) (le_refl _) rfl ht₁ ht₂ rfl).1

/-- Harrison–Havel (1973, Theorem 2.1(ii)): every strict deterministic grammar is unambiguous
(unique leftmost derivation trace for every generated word). -/
theorem strictDet_unambiguous {N T : Type} {G : LRGrammar N T} (hG : IsStrictDetGrammar G)
    {w : List T} {tr₁ tr₂ : List (ProdRule N T)}
    (ht₁ : LeftmostTrace G tr₁ [.nt G.start] (ofTerminals w))
    (ht₂ : LeftmostTrace G tr₂ [.nt G.start] (ofTerminals w)) : tr₁ = tr₂ := by
  rcases hG with ⟨P, ⟨π⟩⟩
  exact (strictDet_block_prefix_and_trace_unique π (tr₁.length + tr₂.length) (le_refl _) rfl ht₁ ht₂
    (List.append_nil w).symm).2.2

/-- Block index for the triple-construction strict deterministic grammar of a DPDA. -/
private inductive TripleBlock (σ Γ : Type) where
  | tm : TripleBlock σ Γ
  | start : TripleBlock σ Γ
  | pair (p : σ) (γ : Γ) : TripleBlock σ Γ
  deriving DecidableEq

private def triplePart {σ Γ T : Type} : Sym (Option (σ × Γ × σ)) T → TripleBlock σ Γ
  | .tm _ => .tm
  | .nt none => .start
  | .nt (some (p, γ, _)) => .pair p γ

private noncomputable def tripleChains {σ Γ T : Type} [Fintype σ] :
    σ → List Γ → List (σ × List (Sym (Option (σ × Γ × σ)) T))
  | r, [] => [(r, [])]
  | r, γ :: rest =>
      Finset.univ.toList.flatMap fun s =>
        (tripleChains s rest).map fun x => (x.1, .nt (some (r, γ, s)) :: x.2)

private theorem mem_tripleChains_cons {σ Γ T : Type} [Fintype σ] {r q : σ} {γ : Γ} {rest : List Γ}
    {rhs : List (Sym (Option (σ × Γ × σ)) T)} :
    (q, rhs) ∈ tripleChains (T := T) r (γ :: rest) ↔
      ∃ s rhs', rhs = .nt (some (r, γ, s)) :: rhs' ∧ (q, rhs') ∈ tripleChains s rest := by
  simp only [tripleChains, List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
    Prod.mk.injEq]
  constructor
  · rintro ⟨s, ⟨q', rhs'⟩, hm, rfl, rfl⟩; exact ⟨s, rhs', rfl, hm⟩
  · rintro ⟨s, rhs', rfl, hm⟩; exact ⟨s, (q, rhs'), hm, rfl, rfl⟩

private theorem tripleChains_det {σ Γ T : Type} [Fintype σ] :
    ∀ (pushed : List Γ) {r q₁ q₂ : σ} {rhs₁ rhs₂ α β₁ β₂ : List (Sym (Option (σ × Γ × σ)) T)},
      (q₁, rhs₁) ∈ tripleChains r pushed → (q₂, rhs₂) ∈ tripleChains r pushed →
      rhs₁ = α ++ β₁ → rhs₂ = α ++ β₂ →
      (∀ X₁ X₂ r₁ r₂, β₁ = X₁ :: r₁ → β₂ = X₂ :: r₂ → triplePart X₁ = triplePart X₂) ∧
      (β₁ = [] → β₂ = [] ∧ q₁ = q₂) := by
  intro pushed; induction pushed with
  | nil =>
      intro r q₁ q₂ rhs₁ rhs₂ α β₁ β₂ h1 h2 e1 e2
      simp only [tripleChains, List.mem_singleton, Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, rfl⟩ := h1; obtain ⟨rfl, rfl⟩ := h2
      have hα : α = [] ∧ β₁ = [] := List.append_eq_nil_iff.mp e1.symm
      have hβ : α = [] ∧ β₂ = [] := List.append_eq_nil_iff.mp e2.symm
      exact ⟨fun _ _ _ _ h _ => (by cases hα.2.symm.trans h), fun _ => ⟨hβ.2, rfl⟩⟩
  | cons γ rest ih =>
      intro r q₁ q₂ rhs₁ rhs₂ α β₁ β₂ h1 h2 e1 e2
      rcases (mem_tripleChains_cons.mp h1) with ⟨s₁, rhs₁', rfl, h1'⟩
      rcases (mem_tripleChains_cons.mp h2) with ⟨s₂, rhs₂', rfl, h2'⟩
      cases α with
      | nil =>
          simp only [List.nil_append] at e1 e2
          exact ⟨fun X₁ X₂ r₁ r₂ h₁ h₂ => by
              rw [h₁] at e1; rw [h₂] at e2
              obtain ⟨rfl, _⟩ := List.cons.inj e1; obtain ⟨rfl, _⟩ := List.cons.inj e2; rfl,
            fun h => by rw [h] at e1; cases e1⟩
      | cons x α' =>
          simp only [List.cons_append, List.cons.injEq] at e1 e2
          obtain ⟨rfl, e1'⟩ := e1; obtain ⟨hs, e2'⟩ := e2
          have hs' : s₁ = s₂ := by cases hs; rfl
          subst hs'; exact ih h1' h2' e1' e2'

private noncomputable def dpdaTripleGrammar {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) : LRGrammar (Option (σ × Γ × σ)) T :=
  { start := none
    prods :=
      (Finset.univ.toList.map fun q : σ =>
        ProdRule.mk none [.nt (some (M.start, M.startStack, q))]) ++
      (Finset.univ.toList.flatMap fun p : σ =>
        Finset.univ.toList.flatMap fun γ : Γ =>
          ((M.step p none γ).toList.flatMap fun tr =>
            (tripleChains tr.1 tr.2).map fun x => ProdRule.mk (some (p, γ, x.1)) x.2) ++
          (T₀.toList.flatMap fun a : T =>
            (M.step p (some a) γ).toList.flatMap fun tr =>
              (tripleChains tr.1 tr.2).map fun x => ProdRule.mk (some (p, γ, x.1)) (.tm a :: x.2))) }

private theorem mem_dpdaTripleGrammar_prods {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) (pr : ProdRule (Option (σ × Γ × σ)) T) :
    pr ∈ (dpdaTripleGrammar M T₀).prods ↔
      (∃ q, pr = ⟨none, [.nt (some (M.start, M.startStack, q))]⟩) ∨
      (∃ p γ q r pushed rhs, (r, pushed) ∈ M.step p none γ ∧ (q, rhs) ∈ tripleChains r pushed ∧
        pr = ⟨some (p, γ, q), rhs⟩) ∨
      (∃ p γ q a r pushed rhs, a ∈ T₀ ∧ (r, pushed) ∈ M.step p (some a) γ ∧
        (q, rhs) ∈ tripleChains r pushed ∧ pr = ⟨some (p, γ, q), .tm a :: rhs⟩) := by
  simp only [dpdaTripleGrammar, List.mem_append, List.mem_map, List.mem_flatMap, Finset.mem_toList,
    Finset.mem_univ, true_and, Prod.exists]
  constructor
  · rintro (⟨q, rfl⟩ | ⟨p, γ, ⟨r, pushed, hst, q, rhs, hch, rfl⟩ | ⟨a, ha, r, pushed, hst, q, rhs, hch, rfl⟩⟩)
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr (Or.inl ⟨p, γ, q, r, pushed, rhs, hst, hch, rfl⟩)
    · exact Or.inr (Or.inr ⟨p, γ, q, a, r, pushed, rhs, ha, hst, hch, rfl⟩)
  · rintro (⟨q, rfl⟩ | ⟨p, γ, q, r, pushed, rhs, hst, hch, rfl⟩ |
      ⟨p, γ, q, a, r, pushed, rhs, ha, hst, hch, rfl⟩)
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr ⟨p, γ, Or.inl ⟨r, pushed, hst, q, rhs, hch, rfl⟩⟩
    · exact Or.inr ⟨p, γ, Or.inr ⟨a, ha, r, pushed, hst, q, rhs, hch, rfl⟩⟩

private theorem dpdaTripleGrammar_strictDet {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) (hdet : M.IsDeterministic) :
    IsStrictDetGrammar (dpdaTripleGrammar M T₀) := by
  refine ⟨TripleBlock σ Γ, ⟨{
    part := triplePart
    tm_same := fun _ _ => rfl
    tm_ne_nt := fun _ A => by cases A <;> simp [triplePart]
    det_step := ?_ }⟩⟩
  intro pr₁ pr₂ h1 h2 hpart α β₁ β₂ e1 e2
  rcases (mem_dpdaTripleGrammar_prods M T₀ pr₁).mp h1 with
    ⟨q₁, rfl⟩ | ⟨p₁, γ₁, q₁, r₁, push₁, rhs₁, hs₁, hc₁, rfl⟩ |
    ⟨p₁, γ₁, q₁, a₁, r₁, push₁, rhs₁, _, hs₁, hc₁, rfl⟩ <;>
  rcases (mem_dpdaTripleGrammar_prods M T₀ pr₂).mp h2 with
    ⟨q₂, rfl⟩ | ⟨p₂, γ₂, q₂, r₂, push₂, rhs₂, hs₂, hc₂, rfl⟩ |
    ⟨p₂, γ₂, q₂, a₂, r₂, push₂, rhs₂, _, hs₂, hc₂, rfl⟩ <;>
  try (simp [triplePart] at hpart)
  · cases α with
    | nil =>
        simp only [List.nil_append] at e1 e2
        exact ⟨fun X₁ X₂ _ _ h₁ h₂ => by
            rw [h₁] at e1; rw [h₂] at e2; obtain ⟨rfl, _⟩ := List.cons.inj e1
            obtain ⟨rfl, _⟩ := List.cons.inj e2; rfl,
          fun h => by rw [h] at e1; cases e1⟩
    | cons x α' =>
        simp only [List.cons_append, List.cons.injEq] at e1 e2
        obtain ⟨rfl, e1'⟩ := e1; obtain ⟨_, e2'⟩ := e2
        have h1n := List.append_eq_nil_iff.mp e1'.symm
        have h2n := List.append_eq_nil_iff.mp e2'.symm
        exact ⟨fun _ _ _ _ h _ => (by cases h1n.2.symm.trans h), fun _ => ⟨h2n.2, rfl⟩⟩
  · obtain ⟨rfl, rfl⟩ := hpart
    have htr : (r₁, push₁) = (r₂, push₂) := Finset.card_le_one.mp (hdet.1 p₁ γ₁) _ hs₁ _ hs₂
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj htr
    have hd := tripleChains_det push₁ hc₁ hc₂ e1 e2
    exact ⟨hd.1, fun h => ⟨(hd.2 h).1, by rw [(hd.2 h).2]⟩⟩
  · obtain ⟨rfl, rfl⟩ := hpart
    exact False.elim (by have := hdet.2.2 p₁ γ₁ ⟨(r₁, push₁), hs₁⟩ a₂; rw [this] at hs₂; simp at hs₂)
  · obtain ⟨rfl, rfl⟩ := hpart
    exact False.elim (by have := hdet.2.2 p₁ γ₁ ⟨(r₂, push₂), hs₂⟩ a₁; rw [this] at hs₁; simp at hs₁)
  · obtain ⟨rfl, rfl⟩ := hpart
    cases α with
    | nil =>
        simp only [List.nil_append] at e1 e2
        exact ⟨fun X₁ X₂ _ _ h₁ h₂ => by
            rw [h₁] at e1; rw [h₂] at e2; obtain ⟨rfl, _⟩ := List.cons.inj e1
            obtain ⟨rfl, _⟩ := List.cons.inj e2; rfl,
          fun h => by rw [h] at e1; cases e1⟩
    | cons x α' =>
        simp only [List.cons_append, List.cons.injEq] at e1 e2
        obtain ⟨rfl, e1'⟩ := e1; obtain ⟨ha, e2'⟩ := e2
        have ha' : a₁ = a₂ := by cases ha; rfl
        subst ha'
        have htr : (r₁, push₁) = (r₂, push₂) := Finset.card_le_one.mp (hdet.2.1 p₁ a₁ γ₁) _ hs₁ _ hs₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj htr
        have hd := tripleChains_det push₁ hc₁ hc₂ e1' e2'
        exact ⟨hd.1, fun h => ⟨(hd.2 h).1, by rw [(hd.2 h).2]⟩⟩

private theorem dpdaTripleGrammar_sound {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) :
    ∀ (m : ℕ) {A : Option (σ × Γ × σ)} {tr : List (ProdRule (Option (σ × Γ × σ)) T)} {w : List T},
      tr.length ≤ m → LeftmostTrace (dpdaTripleGrammar M T₀) tr [.nt A] (ofTerminals w) →
      match A with
      | none => w ∈ M.accepts
      | some (p, γ, q) => PDADerives M ⟨p, w, [γ]⟩ ⟨q, [], []⟩ := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
      intro A tr w hlen ht
      generalize hs0 : ([Sym.nt A] : List (Sym (Option (σ × Γ × σ)) T)) = s0 at ht
      cases ht with
      | refl _ => exact False.elim (not_nt_mem_ofTerminals A w (by rw [← hs0]; simp))
      | @cons pre pr suf _ tr' hpr hrest =>
          have hpre : pre = [] := by
            cases pre with | nil => rfl | cons t _ => have := congrArg List.head? hs0; simp [ofTerminals] at this
          subst hpre
          have hs' : pr.lhs = A ∧ suf = [] := by simpa [ofTerminals] using hs0.symm
          obtain ⟨hA, rfl⟩ := hs'
          have hd : LeftmostTrace (dpdaTripleGrammar M T₀) tr' pr.rhs (ofTerminals w) := by
            simpa [ofTerminals] using hrest
          have hchain : ∀ (pushed : List Γ) {r q : σ} {rhs : List (Sym (Option (σ × Γ × σ)) T)}
              {trc : List (ProdRule (Option (σ × Γ × σ)) T)} {wc : List T},
              (q, rhs) ∈ tripleChains r pushed → trc.length < m →
              LeftmostTrace (dpdaTripleGrammar M T₀) trc rhs (ofTerminals wc) →
              PDADerives M ⟨r, wc, pushed⟩ ⟨q, [], []⟩ := by
            intro pushed; induction pushed with
            | nil =>
                intro r q rhs trc wc hch _ hdc
                simp only [tripleChains, List.mem_singleton, Prod.mk.injEq] at hch
                obtain ⟨rfl, rfl⟩ := hch
                have hwc : wc = [] :=
                  ofTerminals_injective
                    (leftmostTrace_ofTerminals_eq (w := []) (by simpa [ofTerminals] using hdc)).2
                subst hwc; exact .refl
            | cons γ rest ihp =>
                intro r q rhs trc wc hch hlt hdc
                rcases (mem_tripleChains_cons.mp hch) with ⟨s, rhs', rfl, hch'⟩
                rcases leftmostTrace_split_append (α := [.nt (some (r, γ, s))]) (β := rhs') hdc with
                  ⟨tr1, tr2, w1, w2, rfl, rfl, dt1, dt2⟩
                have d1 : PDADerives M ⟨r, w1, [γ]⟩ ⟨s, [], []⟩ :=
                  ih tr1.length (by simp at hlt; omega) (le_refl _) dt1
                have d2 : PDADerives M ⟨s, w2, rest⟩ ⟨q, [], []⟩ :=
                  ihp hch' (by simp at hlt; omega) dt2
                exact pdaDerives_stack_comp d1 d2
          rcases (mem_dpdaTripleGrammar_prods M T₀ pr).mp hpr with
            ⟨q, hpr_eq⟩ | ⟨p, γ, q, r, pushed, rhs, hst, hch, hpr_eq⟩ |
            ⟨p, γ, q, a, r, pushed, rhs, _, hst, hch, hpr_eq⟩
          · rw [hpr_eq] at hA hd; subst hA
            exact ⟨q, ih tr'.length (by simp at hlen; omega) (le_refl _) hd⟩
          · rw [hpr_eq] at hA hd; subst hA
            exact .head (.epsilon hst) (by simpa using hchain pushed hch (by simp at hlen; omega) hd)
          · rw [hpr_eq] at hA hd; subst hA
            rcases leftmostTrace_split_append (α := [.tm a]) (β := rhs) hd with
              ⟨tr1, tr2, w1, w2, rfl, rfl, dt1, dt2⟩
            obtain ⟨rfl, hw1⟩ := leftmostTrace_ofTerminals_eq (w := [a]) dt1
            obtain rfl : w1 = [a] := ofTerminals_injective hw1
            exact .head (.consume hst) (by simpa using hchain pushed hch (by simp at hlen; omega) dt2)

private theorem dpdaTripleGrammar_complete {T σ Γ : Type} [Fintype σ] [Fintype Γ]
    (M : PDA T σ Γ) (T₀ : Finset T) (hT₀ : ∀ p a γ, a ∉ T₀ → M.step p (some a) γ = ∅) :
    ∀ (n : ℕ) {p q : σ} {γ : Γ} {w : List T},
      PDADerivesN M n ⟨p, w, [γ]⟩ ⟨q, [], []⟩ →
      LeftmostDeriv (dpdaTripleGrammar M T₀) [.nt (some (p, γ, q))] (ofTerminals w) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
      intro p q γ w hder
      cases hder with
      | @succ k0 _ _ _ h1 h2 =>
          have hchain : ∀ (pushed : List Γ) {k : ℕ} {r q' : σ} {wc : List T},
              k < k0 + 1 → PDADerivesN M k ⟨r, wc, pushed⟩ ⟨q', [], []⟩ →
              ∃ rhs, (q', rhs) ∈ tripleChains (T := T) r pushed ∧
                LeftmostDeriv (dpdaTripleGrammar M T₀) rhs (ofTerminals wc) := by
            intro pushed; induction pushed with
            | nil =>
                intro k r q' wc _ hdk
                cases hdk with
                | zero _ => exact ⟨[], by simp [tripleChains], .refl⟩
                | succ hs _ => cases hs
            | cons γ' rest ihp =>
                intro k r q' wc hlt hdk
                rcases pdaDerivesN_stack_split (s₁ := [γ']) (s₂ := rest) hdk with
                  ⟨k1, k2, w1, w2, s, hk, rfl, d1, d2⟩
                have hd1 : LeftmostDeriv (dpdaTripleGrammar M T₀) [.nt (some (r, γ', s))] (ofTerminals w1) :=
                  ih k1 (by omega) d1
                rcases ihp (by omega) d2 with ⟨rhs', hch', hd2⟩
                refine ⟨.nt (some (r, γ', s)) :: rhs', mem_tripleChains_cons.mpr ⟨s, rhs', rfl, hch'⟩, ?_⟩
                have hstep1 : LeftmostDeriv (dpdaTripleGrammar M T₀)
                    ([.nt (some (r, γ', s))] ++ rhs') (ofTerminals w1 ++ rhs') :=
                  leftmostDeriv_append_right rhs' hd1
                have hstep2 : LeftmostDeriv (dpdaTripleGrammar M T₀)
                    (ofTerminals w1 ++ rhs') (ofTerminals w1 ++ ofTerminals w2) :=
                  leftmostDeriv_ofTerminals_append w1 hd2
                simpa [ofTerminals_append] using hstep1.trans hstep2
          cases h1 with
          | @epsilon _ r _ _ _ pushed hst =>
              rcases hchain pushed (Nat.lt_succ_self _) (by simpa using h2) with ⟨rhs, hch, hdl⟩
              have hpr : ProdRule.mk (some (p, γ, q)) rhs ∈ (dpdaTripleGrammar M T₀).prods :=
                (mem_dpdaTripleGrammar_prods M T₀ _).mpr
                  (Or.inr (Or.inl ⟨p, γ, q, r, pushed, rhs, hst, hch, rfl⟩))
              exact .head ⟨[], ⟨some (p, γ, q), rhs⟩, [], hpr, by simp [ofTerminals], by simp [ofTerminals]⟩ hdl
          | @consume _ r a w' _ _ pushed hst =>
              have ha : a ∈ T₀ := by
                by_contra hna; rw [hT₀ p a γ hna] at hst; simp at hst
              rcases hchain pushed (Nat.lt_succ_self _) (by simpa using h2) with ⟨rhs, hch, hdl⟩
              have hpr : ProdRule.mk (some (p, γ, q)) (.tm a :: rhs) ∈ (dpdaTripleGrammar M T₀).prods :=
                (mem_dpdaTripleGrammar_prods M T₀ _).mpr
                  (Or.inr (Or.inr ⟨p, γ, q, a, r, pushed, rhs, ha, hst, hch, rfl⟩))
              have hdl' : LeftmostDeriv (dpdaTripleGrammar M T₀) (.tm a :: rhs) (ofTerminals (a :: w')) := by
                simpa [ofTerminals] using leftmostDeriv_ofTerminals_append [a] hdl
              exact .head ⟨[], ⟨some (p, γ, q), .tm a :: rhs⟩, [], hpr,
                by simp [ofTerminals], by simp [ofTerminals]⟩ hdl'

/-- Forward direction of Harrison–Havel (1973, Theorem 2.2): every empty-stack DPDA language is
generated by a strict deterministic grammar. -/
theorem emptyStack_dpda_to_strictDet {T : Type} {L : Language T} (hL : IsEmptyStackDCFL L) :
    IsStrictDetLanguage L := by
  rcases hL with ⟨σ, Γ, _, _, M, hdet, ⟨T₀, hT₀⟩, rfl⟩
  refine ⟨Option (σ × Γ × σ), dpdaTripleGrammar M T₀, dpdaTripleGrammar_strictDet M T₀ hdet, ?_⟩
  ext w; constructor
  · intro hw
    rcases leftmostTrace_of_leftmostDeriv (rightmostDeriv_to_leftmostDeriv hw) with ⟨tr, ht⟩
    exact dpdaTripleGrammar_sound M T₀ tr.length (le_refl _) ht
  · rintro ⟨q, hder⟩
    rcases (pdaDerives_iff_exists_n M).mp hder with ⟨n, hn⟩
    have hdl := dpdaTripleGrammar_complete M T₀ hT₀ n hn
    have hpr : ProdRule.mk (T := T) (none : Option (σ × Γ × σ)) [.nt (some (M.start, M.startStack, q))] ∈
        (dpdaTripleGrammar M T₀).prods :=
      (mem_dpdaTripleGrammar_prods M T₀ _).mpr (Or.inl ⟨q, rfl⟩)
    exact leftmostDeriv_to_rightmostDeriv
      (.head ⟨[], ⟨none, [.nt (some (M.start, M.startStack, q))]⟩, [], hpr,
        by simp [dpdaTripleGrammar, ofTerminals], by simp [ofTerminals]⟩ hdl)

section StrictDetToEmptyStackDPDA
open Classical

private noncomputable def sdUsedNT {N T : Type} (G : LRGrammar N T) : Finset N :=
  insert G.start (G.prods.map (·.lhs)).toFinset

private noncomputable def sdUsedBlock {N T P : Type} (G : LRGrammar N T) (π : StrictDetPartition G P) : Finset P :=
  insert (π.part (.nt G.start)) (G.prods.flatMap fun p => π.part (.nt p.lhs) :: p.rhs.map π.part).toFinset

private noncomputable def sdUsedPrefix {N T : Type} (G : LRGrammar N T) : Finset (List (Sym N T)) :=
  insert [] (G.prods.flatMap fun p => p.rhs.inits).toFinset

private noncomputable def sdUsedTm {N T : Type} (G : LRGrammar N T) : Finset T :=
  (G.prods.flatMap fun p => p.rhs.filterMap fun s => match s with | .tm t => some t | .nt _ => none).toFinset

private theorem mem_sdUsedPrefix_of_append {N T : Type} {G : LRGrammar N T} {p : ProdRule N T}
    {α β : List (Sym N T)} (hp : p ∈ G.prods) (heq : p.rhs = α ++ β) : α ∈ sdUsedPrefix G := by
  simp only [sdUsedPrefix, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap, List.mem_inits]
  exact Or.inr ⟨p, hp, ⟨β, heq.symm⟩⟩

private theorem mem_sdUsedBlock_of_rhs {N T P : Type} {G : LRGrammar N T} {π : StrictDetPartition G P}
    {p : ProdRule N T} {X : Sym N T} (hp : p ∈ G.prods) (hX : X ∈ p.rhs) : π.part X ∈ sdUsedBlock G π := by
  simp only [sdUsedBlock, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap, List.mem_cons, List.mem_map]
  exact Or.inr ⟨p, hp, Or.inr ⟨X, hX, rfl⟩⟩

private theorem mem_sdUsedNT_of_prod {N T : Type} {G : LRGrammar N T} {p : ProdRule N T}
    (hp : p ∈ G.prods) : p.lhs ∈ sdUsedNT G := by
  simp only [sdUsedNT, Finset.mem_insert, List.mem_toFinset, List.mem_map]; exact Or.inr ⟨p, hp, rfl⟩

private theorem mem_sdUsedTm_of_rhs {N T : Type} {G : LRGrammar N T} {p : ProdRule N T} {t : T}
    (hp : p ∈ G.prods) (ht : .tm t ∈ p.rhs) : t ∈ sdUsedTm G := by
  simp only [sdUsedTm, List.mem_toFinset, List.mem_flatMap, List.mem_filterMap]
  exact ⟨p, hp, .tm t, ht, rfl⟩

private inductive SDState {N T : Type} (G : LRGrammar N T) where
  | init : SDState G
  | parse : SDState G
  | ret (A : { A : N // A ∈ sdUsedNT G }) : SDState G

private noncomputable instance instFintypeSDState {N T : Type} (G : LRGrammar N T) : Fintype (SDState G) :=
  Fintype.ofEquiv (Unit ⊕ Unit ⊕ { A : N // A ∈ sdUsedNT G })
    { toFun := fun | .inl () => .init | .inr (.inl ()) => .parse | .inr (.inr A) => .ret A
      invFun := fun | .init => .inl () | .parse => .inr (.inl ()) | .ret A => .inr (.inr A)
      left_inv := fun | .inl () => rfl | .inr (.inl ()) => rfl | .inr (.inr _) => rfl
      right_inv := fun | .init => rfl | .parse => rfl | .ret _ => rfl }

private abbrev SDFrame {N T P : Type} (G : LRGrammar N T) (π : StrictDetPartition G P) :=
  { b : P // b ∈ sdUsedBlock G π } × { α : List (Sym N T) // α ∈ sdUsedPrefix G }

private noncomputable def strictDetPDA {N T P : Type} (G : LRGrammar N T) (π : StrictDetPartition G P) :
    PDA T (SDState G) (Option (SDFrame G π)) :=
  { start := .init
    startStack := none
    step := fun st aOpt top =>
      match st, aOpt, top with
      | .init, none, none =>
          {(.parse, [some (⟨π.part (.nt G.start), by simp [sdUsedBlock]⟩, ⟨[], by simp [sdUsedPrefix]⟩), none])}
      | .ret A, none, none =>
          if A.1 = G.start then {(.parse, [])} else ∅
      | .ret A, none, some (b, α) =>
          if h : ∃ p ∈ G.prods, π.part (.nt p.lhs) = b.1 ∧ ∃ r, p.rhs = α.1 ++ .nt A.1 :: r then
            {(.parse, [some (b, ⟨α.1 ++ [.nt A.1],
              let ⟨_, hp, _, _, hr⟩ := h
              mem_sdUsedPrefix_of_append hp (by simpa [List.append_assoc] using hr)⟩)])}
          else ∅
      | .parse, none, some (b, α) =>
          if h2 : ∃ p ∈ G.prods, π.part (.nt p.lhs) = b.1 ∧ p.rhs = α.1 then
            {(.ret ⟨h2.choose.lhs, mem_sdUsedNT_of_prod h2.choose_spec.1⟩, [])}
          else if h3 : ∃ p ∈ G.prods, π.part (.nt p.lhs) = b.1 ∧ ∃ B r, p.rhs = α.1 ++ .nt B :: r then
            have hBmem : .nt h3.choose_spec.2.2.choose ∈ h3.choose.rhs := by
              rcases h3.choose_spec.2.2.choose_spec with ⟨r, hr⟩
              exact (congrArg (Sym.nt h3.choose_spec.2.2.choose ∈ ·) hr).mpr (by simp)
            {(.parse, [some (⟨π.part (.nt h3.choose_spec.2.2.choose),
              mem_sdUsedBlock_of_rhs h3.choose_spec.1 hBmem⟩,
              ⟨[], by simp [sdUsedPrefix]⟩), some (b, α)])}
          else ∅
      | .parse, some t, some (b, α) =>
          if h4 : ∃ p ∈ G.prods, π.part (.nt p.lhs) = b.1 ∧ ∃ r, p.rhs = α.1 ++ .tm t :: r then
            {(.parse, [some (b, ⟨α.1 ++ [.tm t],
              let ⟨_, hp, _, _, hr⟩ := h4
              mem_sdUsedPrefix_of_append hp (by simpa [List.append_assoc] using hr)⟩)])}
          else ∅
      | _, _, _ => ∅ }

private theorem strictDetPDA_det {N T P : Type} (G : LRGrammar N T) (π : StrictDetPartition G P) :
    (strictDetPDA G π).IsDeterministic := by
  refine ⟨fun q γ => ?_, fun q a γ => ?_, fun q γ hne a => ?_⟩
  · cases q <;> cases γ <;> simp only [strictDetPDA]
    · exact le_refl 1
    · simp
    · simp
    · split_ifs <;> simp
    · split_ifs <;> simp
    · split_ifs <;> simp
  · cases q <;> cases γ <;> simp only [strictDetPDA]
    · simp
    · simp
    · simp
    · split_ifs <;> simp
    · simp
    · simp
  · cases q with
    | init => cases γ <;> simp [strictDetPDA]
    | ret A => cases γ <;> simp [strictDetPDA]
    | parse =>
        cases γ with
        | none => simp [strictDetPDA]
        | some fr =>
            simp only [strictDetPDA] at hne ⊢
            split_ifs with h4
            · rcases h4 with ⟨p4, hp4, hb4, r4, hr4⟩
              split_ifs at hne with h2 h3
              · rcases h2 with ⟨p2, hp2, hb2, hr2⟩
                have hbad := (π.det_step hp2 hp4 (hb2.trans hb4.symm) _ [] (.tm a :: r4)
                  (by simpa using hr2) hr4).2 rfl
                cases hbad.1
              · rcases h3 with ⟨p3, hp3, hb3, B, r3, hr3⟩
                have hbad := (π.det_step hp4 hp3 (hb4.trans hb3.symm) _ (.tm a :: r4) (.nt B :: r3)
                  hr4 hr3).1 (.tm a) (.nt B) r4 r3 rfl rfl
                exact False.elim (π.tm_ne_nt a B hbad)
              · simp at hne
            · rfl

private theorem strictDetPDA_finite_support {N T P : Type} (G : LRGrammar N T) (π : StrictDetPartition G P) :
    ∀ q a γ, a ∉ sdUsedTm G → (strictDetPDA G π).step q (some a) γ = ∅ := by
  intro q a γ hna
  cases q <;> cases γ <;> simp only [strictDetPDA]
  split_ifs with h4
  · rcases h4 with ⟨p, hp, _, r, hr⟩
    exact False.elim (hna (mem_sdUsedTm_of_rhs hp (by rw [hr]; simp)))
  · rfl

private theorem strictDetPDA_complete_aux {N T P : Type} (G : LRGrammar N T) (π : StrictDetPartition G P) :
    ∀ (m : ℕ) {A : N} (hA : A ∈ sdUsedNT G) (hb : π.part (.nt A) ∈ sdUsedBlock G π)
      {tr : List (ProdRule N T)} {w : List T},
      tr.length ≤ m → LeftmostTrace G tr [.nt A] (ofTerminals w) →
      PDADerives (strictDetPDA G π) ⟨.parse, w, [some (⟨π.part (.nt A), hb⟩, ⟨[], by simp [sdUsedPrefix]⟩)]⟩
        ⟨.ret ⟨A, hA⟩, [], []⟩ := by
  intro m; induction m using Nat.strong_induction_on with
  | h m ih =>
      intro A hA hb tr w hlen ht
      generalize hs0 : ([Sym.nt A] : List (Sym N T)) = s0 at ht
      cases ht with
      | refl _ => exact False.elim (not_nt_mem_ofTerminals A w (by rw [← hs0]; simp))
      | @cons pre p suf _ tr' hp hrest =>
          have hpre : pre = [] := by
            cases pre with | nil => rfl | cons t _ => have := congrArg List.head? hs0; simp [ofTerminals] at this
          subst hpre
          have hs' : p.lhs = A ∧ suf = [] := by simpa [ofTerminals] using hs0.symm
          obtain ⟨hpA, rfl⟩ := hs'
          have hdl : LeftmostTrace G tr' p.rhs (ofTerminals w) := by simpa [ofTerminals] using hrest
          have hwalk : ∀ (β α : List (Sym N T)) (hα : α ∈ sdUsedPrefix G)
              (trc : List (ProdRule N T)) (wc : List T),
              p.rhs = α ++ β → trc.length < m → LeftmostTrace G trc β (ofTerminals wc) →
              PDADerives (strictDetPDA G π) ⟨.parse, wc, [some (⟨π.part (.nt A), hb⟩, ⟨α, hα⟩)]⟩
                ⟨.ret ⟨A, hA⟩, [], []⟩ := by
            intro β; induction β with
            | nil =>
                intro α hα trc wc hr _ dt
                obtain ⟨rfl, hwc⟩ := leftmostTrace_ofTerminals_eq (w := []) (by simpa [ofTerminals] using dt)
                obtain rfl : wc = [] := ofTerminals_injective hwc
                have hst : (SDState.ret ⟨A, hA⟩, []) ∈
                    (strictDetPDA G π).step .parse none (some (⟨π.part (.nt A), hb⟩, ⟨α, hα⟩)) := by
                  simp only [strictDetPDA]; split_ifs with h2' h3'
                  · simp only [Finset.mem_singleton, Prod.mk.injEq, and_true]
                    congr 1; apply Subtype.ext
                    have hd := (π.det_step h2'.choose_spec.1 hp (by rw [h2'.choose_spec.2.1, hpA]) α [] []
                      (by simpa using h2'.choose_spec.2.2) (by simpa using hr)).2 rfl
                    exact (hd.2.trans hpA).symm
                  · exact False.elim (h2' ⟨p, hp, by rw [hpA], by simpa using hr⟩)
                  · exact False.elim (h2' ⟨p, hp, by rw [hpA], by simpa using hr⟩)
                exact Relation.ReflTransGen.head (.epsilon hst) .refl
            | cons X rest ihβ =>
                intro α hα trc wc hr hlt dt
                rcases leftmostTrace_split_append (α := [X]) (β := rest) dt with
                  ⟨t1, t2, w1, w2, rfl, rfl, dt1, dt2⟩
                cases X with
                | tm t =>
                    obtain ⟨rfl, hw1⟩ := leftmostTrace_ofTerminals_eq (w := [t]) dt1
                    obtain rfl : w1 = [t] := ofTerminals_injective hw1
                    have hα' : α ++ [.tm t] ∈ sdUsedPrefix G :=
                      mem_sdUsedPrefix_of_append hp (by simpa [List.append_assoc] using hr)
                    have hst : (SDState.parse, [some (⟨π.part (.nt A), hb⟩, ⟨α ++ [.tm t], hα'⟩)]) ∈
                        (strictDetPDA G π).step .parse (some t) (some (⟨π.part (.nt A), hb⟩, ⟨α, hα⟩)) := by
                      simp only [strictDetPDA]; split_ifs with h4'
                      · simp
                      · exact False.elim (h4' ⟨p, hp, by rw [hpA], rest, hr⟩)
                    have htail := ihβ (α ++ [.tm t]) hα' t2 w2
                      (by simpa [List.append_assoc] using hr) (by simp at hlt; omega) dt2
                    exact Relation.ReflTransGen.head (.consume hst) (by simpa using htail)
                | nt B =>
                    have hBblk : π.part (.nt B) ∈ sdUsedBlock G π :=
                      mem_sdUsedBlock_of_rhs hp (by rw [hr]; simp)
                    have hBnt : B ∈ sdUsedNT G := by
                      generalize hsb : ([Sym.nt B] : List (Sym N T)) = sb at dt1
                      cases dt1 with
                      | refl _ => exact False.elim (not_nt_mem_ofTerminals B w1 (by rw [← hsb]; simp))
                      | @cons preB pB _ _ _ hpB _ =>
                          have hpreB : preB = [] := by
                            cases preB with
                            | nil => rfl
                            | cons t _ => have := congrArg List.head? hsb; simp [ofTerminals] at this
                          subst hpreB
                          have hB' : pB.lhs = B := (by simpa [ofTerminals] using hsb.symm : pB.lhs = B ∧ _).1
                          rw [← hB']; exact mem_sdUsedNT_of_prod hpB
                    have hst1 : (SDState.parse, [some (⟨π.part (.nt B), hBblk⟩, ⟨[], by simp [sdUsedPrefix]⟩),
                        some (⟨π.part (.nt A), hb⟩, ⟨α, hα⟩)]) ∈
                        (strictDetPDA G π).step .parse none (some (⟨π.part (.nt A), hb⟩, ⟨α, hα⟩)) := by
                      simp only [strictDetPDA]; split_ifs with h2' h3'
                      · rcases h2' with ⟨p', hp', hb', hr'⟩
                        cases ((π.det_step hp' hp (by rw [hb', hpA]) α [] (.nt B :: rest)
                          (by simpa using hr') hr).2 rfl).1
                      · simp only [Finset.mem_singleton, Prod.mk.injEq, true_and, List.cons.injEq,
                          Option.some.injEq, and_true]
                        apply Subtype.ext
                        rcases h3'.choose_spec.2.2.choose_spec with ⟨r', hr'⟩
                        exact ((π.det_step h3'.choose_spec.1 hp (by rw [h3'.choose_spec.2.1, hpA])
                          α (.nt _ :: r') (.nt B :: rest) hr' hr).1 _ _ _ _ rfl rfl).symm
                      · exact False.elim (h3' ⟨p, hp, by rw [hpA], B, rest, hr⟩)
                    have hsub : PDADerives (strictDetPDA G π)
                        ⟨.parse, w1, [some (⟨π.part (.nt B), hBblk⟩, ⟨[], by simp [sdUsedPrefix]⟩)]⟩
                        ⟨.ret ⟨B, hBnt⟩, [], []⟩ :=
                      ih t1.length (by simp at hlt; omega) hBnt hBblk (le_refl _) dt1
                    have hsub_lift := pdaDerives_lift w2 [some (⟨π.part (.nt A), hb⟩, ⟨α, hα⟩)] hsub
                    have hα' : α ++ [.nt B] ∈ sdUsedPrefix G :=
                      mem_sdUsedPrefix_of_append hp (by simpa [List.append_assoc] using hr)
                    have hst2 : (SDState.parse, [some (⟨π.part (.nt A), hb⟩, ⟨α ++ [.nt B], hα'⟩)]) ∈
                        (strictDetPDA G π).step (.ret ⟨B, hBnt⟩) none
                          (some (⟨π.part (.nt A), hb⟩, ⟨α, hα⟩)) := by
                      simp only [strictDetPDA]; split_ifs with hr'
                      · simp
                      · exact False.elim (hr' ⟨p, hp, by rw [hpA], rest, hr⟩)
                    have htail := ihβ (α ++ [.nt B]) hα' t2 w2 (by simpa [List.append_assoc] using hr)
                      (by simp at hlt; omega) dt2
                    have hpre1 : PDADerives (strictDetPDA G π)
                        ⟨.parse, w1 ++ w2, [some (⟨π.part (.nt A), hb⟩, ⟨α, hα⟩)]⟩
                        ⟨.ret ⟨B, hBnt⟩, w2, [some (⟨π.part (.nt A), hb⟩, ⟨α, hα⟩)]⟩ :=
                      Relation.ReflTransGen.head (.epsilon hst1) (by simpa using hsub_lift)
                    exact hpre1.trans (Relation.ReflTransGen.head (.epsilon hst2) (by simpa using htail))
          exact hwalk p.rhs [] (by simp [sdUsedPrefix]) tr' w rfl (by simp at hlen; omega) hdl

private theorem strictDetPDA_sound_aux {N T P : Type} (G : LRGrammar N T) (π : StrictDetPartition G P) :
    ∀ (n : ℕ) {b : { b : P // b ∈ sdUsedBlock G π }} {α : { α : List (Sym N T) // α ∈ sdUsedPrefix G }}
      {w : List T} {q : SDState G},
      PDADerivesN (strictDetPDA G π) n ⟨.parse, w, [some (b, α)]⟩ ⟨q, [], []⟩ →
      ∃ A : { A : N // A ∈ sdUsedNT G }, q = .ret A ∧
        ∃ p ∈ G.prods, π.part (.nt p.lhs) = b.1 ∧ p.lhs = A.1 ∧
          ∃ β, p.rhs = α.1 ++ β ∧ LeftmostDeriv G β (ofTerminals w) := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
      intro b α w q hder
      cases hder with
      | @succ k _ c₂ _ h1 h2 =>
          cases h1 with
          | @epsilon _ q' _ _ _ pushed hst =>
              simp only [strictDetPDA] at hst
              split_ifs at hst with h2c h3c
              · simp only [Finset.mem_singleton, Prod.mk.injEq] at hst
                obtain ⟨rfl, rfl⟩ := hst
                cases h2 with
                | zero _ =>
                    refine ⟨⟨h2c.choose.lhs, mem_sdUsedNT_of_prod h2c.choose_spec.1⟩, rfl,
                      h2c.choose, h2c.choose_spec.1, h2c.choose_spec.2.1, rfl, [],
                      by simpa using h2c.choose_spec.2.2, by simpa [ofTerminals] using Relation.ReflTransGen.refl⟩
                | succ hs _ => cases hs
              · simp only [Finset.mem_singleton, Prod.mk.injEq] at hst
                obtain ⟨rfl, rfl⟩ := hst
                have hB0mem : .nt h3c.choose_spec.2.2.choose ∈ h3c.choose.rhs := by
                  rcases h3c.choose_spec.2.2.choose_spec with ⟨r, hr⟩
                  exact (congrArg (Sym.nt h3c.choose_spec.2.2.choose ∈ ·) hr).mpr (by simp)
                set b' : { b : P // b ∈ sdUsedBlock G π } :=
                  ⟨π.part (.nt h3c.choose_spec.2.2.choose), mem_sdUsedBlock_of_rhs h3c.choose_spec.1 hB0mem⟩
                have h2' : PDADerivesN (strictDetPDA G π) k
                    ⟨.parse, w, [some (b', ⟨[], by simp [sdUsedPrefix]⟩)] ++ [some (b, α)]⟩ ⟨q, [], []⟩ := by
                  simpa using h2
                rcases pdaDerivesN_stack_split h2' with ⟨k1, k2, w1, w2, q1, hk, rfl, d1, d2⟩
                rcases ih k1 (by omega) d1 with ⟨B, rfl, pB, hpB, _, hpBlhs, βB, hrB, hdB⟩
                have hBderiv : LeftmostDeriv G [.nt B.1] (ofTerminals w1) := by
                  have hβB : pB.rhs = βB := by simpa using hrB
                  rw [← hpBlhs]
                  exact .head ⟨[], pB, [], hpB, by simp [ofTerminals], by simp [ofTerminals]⟩ (hβB ▸ hdB)
                cases d2 with
                | @succ k2' _ _ _ hs2 d2' =>
                    cases hs2 with
                    | @consume _ _ _ _ _ _ _ hbad => simp [strictDetPDA] at hbad
                    | @epsilon _ q2 _ _ _ pushed2 hst2 =>
                        simp only [strictDetPDA] at hst2
                        split_ifs at hst2 with hrcond
                        · simp only [Finset.mem_singleton, Prod.mk.injEq] at hst2
                          obtain ⟨rfl, rfl⟩ := hst2
                          rcases ih k2' (by omega) (by simpa using d2') with
                            ⟨A, rfl, p, hp, hpb, hpA, β', hr', hd'⟩
                          refine ⟨A, rfl, p, hp, hpb, hpA, .nt B.1 :: β',
                            by simpa [List.append_assoc] using hr', ?_⟩
                          have hst_l := leftmostDeriv_append_right β' hBderiv
                          have hst_r := leftmostDeriv_ofTerminals_append w1 hd'
                          simpa [ofTerminals_append] using hst_l.trans hst_r
                        · simp at hst2
              · simp at hst
          | @consume _ q' t w' _ _ pushed hst =>
              simp only [strictDetPDA] at hst
              split_ifs at hst with h4c
              · simp only [Finset.mem_singleton, Prod.mk.injEq] at hst
                obtain ⟨rfl, rfl⟩ := hst
                rcases ih k (Nat.lt_succ_self _) (by simpa using h2) with
                  ⟨A, rfl, p, hp, hpb, hpA, β', hr', hd'⟩
                refine ⟨A, rfl, p, hp, hpb, hpA, .tm t :: β',
                  by simpa [List.append_assoc] using hr', ?_⟩
                simpa [ofTerminals] using leftmostDeriv_ofTerminals_append [t] hd'
              · simp at hst

/-- Reverse direction of Harrison–Havel (1973, Theorem 2.2): every strict deterministic language
is accepted by an empty-stack deterministic PDA without an endmarker. -/
theorem strictDet_to_emptyStack_dpda {T : Type} {L : Language T} (hL : IsStrictDetLanguage L) :
    IsEmptyStackDCFL L := by
  rcases hL with ⟨N, G, ⟨P, ⟨π⟩⟩, rfl⟩
  refine ⟨SDState G, Option (SDFrame G π), inferInstance, inferInstance, strictDetPDA G π,
    strictDetPDA_det G π, ⟨sdUsedTm G, strictDetPDA_finite_support G π⟩, ?_⟩
  ext w; constructor
  · rintro ⟨qf, hder⟩
    rcases (pdaDerives_iff_exists_n (strictDetPDA G π)).mp hder with ⟨n, hn⟩
    cases hn with
    | succ h1 h2 =>
        cases h1 with
        | consume hbad => simp [strictDetPDA] at hbad
        | @epsilon _ _ _ _ _ pushed hst =>
            simp only [strictDetPDA, Finset.mem_singleton, Prod.mk.injEq] at hst
            obtain ⟨rfl, rfl⟩ := hst
            have h2' : PDADerives (strictDetPDA G π)
                ⟨.parse, w, [some (⟨π.part (.nt G.start), by simp [sdUsedBlock]⟩,
                  ⟨[], by simp [sdUsedPrefix]⟩)] ++ [none]⟩ ⟨qf, [], []⟩ :=
              (pdaDerives_iff_exists_n (strictDetPDA G π)).mpr ⟨_, by simpa using h2⟩
            rcases pdaDerives_stack_split h2' with ⟨w1, w2, q1, rfl, d1, d2⟩
            rcases (pdaDerives_iff_exists_n (strictDetPDA G π)).mp d1 with ⟨n1, dn1⟩
            rcases strictDetPDA_sound_aux G π n1 dn1 with ⟨A, rfl, p, hp, _, hpA, β, hr, hd⟩
            rcases (pdaDerives_iff_exists_n (strictDetPDA G π)).mp d2 with ⟨n2, dn2⟩
            cases dn2 with
            | succ hs2 d2' =>
                cases hs2 with
                | consume hbad => simp [strictDetPDA] at hbad
                | @epsilon _ _ _ _ _ pushed2 hst2 =>
                    simp only [strictDetPDA] at hst2
                    split_ifs at hst2 with hAstart
                    · simp only [Finset.mem_singleton, Prod.mk.injEq] at hst2
                      obtain ⟨rfl, rfl⟩ := hst2
                      cases d2' with
                      | zero _ =>
                          have hβ : p.rhs = β := by simpa using hr
                          have hdl : LeftmostDeriv G [.nt G.start] (ofTerminals w1) := by
                            rw [← hAstart, ← hpA]
                            exact .head ⟨[], p, [], hp, by simp [ofTerminals], by simp [ofTerminals]⟩ (hβ ▸ hd)
                          rw [List.append_nil]
                          exact leftmostDeriv_to_rightmostDeriv hdl
                      | succ hbad _ => cases hbad
                    · simp at hst2
  · intro hw
    rcases leftmostTrace_of_leftmostDeriv (rightmostDeriv_to_leftmostDeriv hw) with ⟨tr, ht⟩
    have hmain := strictDetPDA_complete_aux G π tr.length (by simp [sdUsedNT]) (by simp [sdUsedBlock]) (le_refl _) ht
    have hlift := pdaDerives_lift [] [none] hmain
    have hst0 : (SDState.parse, [some (⟨π.part (.nt G.start), by simp [sdUsedBlock]⟩,
        ⟨[], by simp [sdUsedPrefix]⟩), none]) ∈
        (strictDetPDA G π).step .init none none := by simp [strictDetPDA]
    have hst1 : (SDState.parse, []) ∈
        (strictDetPDA G π).step (.ret ⟨G.start, by simp [sdUsedNT]⟩) none none := by
      simp [strictDetPDA]
    have hpre0 : PDADerives (strictDetPDA G π) ⟨.init, w, [none]⟩
        ⟨.ret ⟨G.start, by simp [sdUsedNT]⟩, [], [none]⟩ :=
      Relation.ReflTransGen.head (.epsilon hst0) (by simpa using hlift)
    exact ⟨.parse, hpre0.trans (Relation.ReflTransGen.head (.epsilon hst1) .refl)⟩

end StrictDetToEmptyStackDPDA

/-- Harrison–Havel (1973, Theorem 2.2): a language is strict deterministic if and only if it is
accepted by an empty-stack deterministic pushdown automaton without an endmarker. -/
theorem harrison_havel_73_strictDet_iff_emptyStack_dpda {T : Type} {L : Language T} :
    IsStrictDetLanguage L ↔ IsEmptyStackDCFL L :=
  ⟨strictDet_to_emptyStack_dpda, emptyStack_dpda_to_strictDet⟩

end HarrisonHavel73StrictDeterministic

end PNP.StearnsValiantStrictDet
