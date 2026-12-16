/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Hart78LogSpaceTransducerAndPadCore
import PNP.OlkhovskyO21LinConjGrammarCore
import PNP.OlkhovskyO21AlignedNormalizationTheorem
import PNP.OlkhovskyO21LogSpaceParserTheorem

/-!
# `LL(k)` Linear Conjunctive Grammar Collapse and `L` Membership Atlas (`PNP.OlkhovskyO21LLConjunctiveAtlas`)

Unified `0`-Mathlib formalization of Ilya Olkhovsky and Alexander Okhotin,
*On LL(k) linear conjunctive grammars* (`arXiv:2112.08014v1`, Dec 2021), over
`PNP.Hart78LogSpaceTransducerAndPadCore`:

1. **Unified Atlas Theorem (`olkhovsky21_complete_atlas`):**
   Given any `k : Nat` (including `k = 0`) and any `LL(k)` linear conjunctive grammar `(G, tbl)`,
   produces a single equivalent aligned `LL(1)` grammar `(G', tbl')` over `G.terminals`
   simultaneously certifying **Theorem 1** (`olkhovsky21_llk_to_aligned_ll1`), **Lemma 8**
   (`olkhovsky21_stack_card_le_nonterms`), and **Theorem 2** (guarded succinct parser exactness,
   concrete `Hart78.LogSpaceComputes` and `Hart78.InLogSpace` certification of `ll1LogSpaceParser`,
   automatic polynomial time on the two-way read-only input tape via
   `logSpaceComputes_poly_time_and_length`, and the standalone verified `O(n)` deterministic
   RAM-model step-count recurrence `olkhovsky21_succinct_parser_linear_time`).
2. **Kernel-Checked Executable Witnesses (`by decide`):**
   - Certified aligned `LL(1)` grammar for the non-context-free language `{ a^n b^n c^n | n ≥ 0 }`
     with `InLogSpace` membership and positive/negative `by decide` parser receipts.
   - Four certified `IsAlignedLL1` negative controls exercising all three soundness guards of the
     succinct parser: `"ab"` (Guard 1a), `"dabc"` (Guard 1b), `"aaaabbbb"` (Guard 3: `|Z'| = 3 > 2`
     under `unguardedSuccinctStep` vs. slot-collision rejection), and `"a"` (Guard 2 overlap).

## References

- I. Olkhovsky and A. Okhotin, *On LL(k) linear conjunctive grammars*,
  `arXiv:2112.08014v1 [cs.FL]`, December 2021.
-/

namespace PNP.OlkhovskyO21LLConjunctiveAtlas

open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.OlkhovskyO21LinConjGrammarCore
open PNP.OlkhovskyO21AlignedNormalizationTheorem
open PNP.OlkhovskyO21LogSpaceParserTheorem

/-! ## Section 1: Unified Public Atlas Bundle (`Theorem 1`, `Lemma 8`, `Theorem 2`) -/

/-- **Complete Olkhovsky–Okhotin (2021) Atlas:**
    For every `k : Nat` and every `LL(k)` linear conjunctive grammar `(G, tbl)`, there exists an
    equivalent aligned `LL(1)` grammar `(G', tbl')` over `G.terminals` simultaneously witnessing
    `Theorem 1`, `Lemma 8`, guarded succinct parser exactness, `Hart78.LogSpaceComputes`,
    `Hart78.InLogSpace`, faithful fixed-width binary encoding, automatic two-way polynomial time,
    and the standalone `O(n)` deterministic RAM-model step-count bound. -/
theorem olkhovsky21_complete_atlas {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    (G : LCGGrammar Sym N) (tbl : LLTable Sym N) (k : Nat) (hll : IsLLk G tbl k) :
    ∃ (N' : Type) (_ : DecidableEq N') (G' : LCGGrammar Sym N') (tbl' : LLTable Sym N'),
      G'.terminals = G.terminals ∧
      IsAlignedLL1 G' tbl' ∧
      (∀ w, InLang G' w ↔ InLang G w) ∧
      (∀ w, InLang G w → ∀ i ≤ w.length,
        ∃ Z_i, stackTrace G' tbl' w i = some Z_i ∧ Z_i.Nodup ∧
          (∀ A v₁ v₂, (A, v₁) ∈ Z_i → (A, v₂) ∈ Z_i → v₁ = v₂) ∧
          Z_i.length ≤ G'.nonterms.length) ∧
      (∀ w, succinctParserAccepts G' tbl' w = true ↔ InLang G w) ∧
      LogSpaceComputes (ll1LogSpaceParser G' tbl') (parserSpaceC G') (parserSpaceD G')
        (fun x => [encodedLangAligned G' tbl' x]) ∧
      InLogSpace (encodedLangAligned G' tbl') ∧
      (∀ x : Word, encodedLangAligned G' tbl' x = true ↔
        ∃ w : List Sym, decodeWord G x = some w ∧ InLang G w) ∧
      (∀ w : List Sym, (∀ a ∈ w, a ∈ G.terminals) →
        (encodedLangAligned G' tbl' (encodeString G w) = true ↔ InLang G w)) ∧
      (∀ x : Word,
        let W := workSpaceLimit (parserSpaceC G') (parserSpaceD G') x.length
        let N := 2 ^ W * (x.length + 2)
        (runSteps (ll1LogSpaceParser G' tbl') x N
          (initCfg (ll1LogSpaceParser G' tbl'))).1.halted = true ∧
        (runSteps (ll1LogSpaceParser G' tbl') x N
          (initCfg (ll1LogSpaceParser G' tbl'))).2 = [encodedLangAligned G' tbl' x] ∧
        N ≤ 2 ^ parserSpaceD G' * (x.length + 2) ^ (parserSpaceC G' + 1)) ∧
      (∀ w : List Sym, succinctTotalCost G' tbl' w ≤ succinctStepBound G' * (w.length + 1)) := by
  rcases olkhovsky21_llk_to_aligned_ll1 G tbl k hll with
    ⟨N', instN', G', tbl', hterm', ⟨hal', hll'⟩, hlang'⟩
  letI := instN'
  refine ⟨N', instN', G', tbl', hterm', ⟨hal', hll'⟩, hlang',
    fun w hmem i hi => olkhovsky21_stack_card_le_nonterms hal' hll' ((hlang' w).mpr hmem) i hi,
    fun w => (succinctParserAccepts_iff_inLang hal' hll' w).trans (hlang' w),
    olkhovsky21_aligned_ll1_logspace_computes hll',
    olkhovsky21_aligned_ll1_in_logspace hll', ?_, ?_,
    fun x => olkhovsky21_aligned_ll1_poly_time hll' x,
    fun w => olkhovsky21_succinct_parser_linear_time hll' w⟩
  · intro x
    rw [encodedLangAligned_eq_true_iff hal' hll', decodeWord_eq_of_terminals hterm']
    exact ⟨fun ⟨w, hdw, hm⟩ => ⟨w, hdw, (hlang' w).mp hm⟩,
      fun ⟨w, hdw, hm⟩ => ⟨w, hdw, (hlang' w).mpr hm⟩⟩
  · intro w hwm
    rw [encodedLangAligned_eq_true_iff hal' hll', decodeWord_eq_of_terminals hterm',
      decodeWord_encodeString hwm]
    simp only [Option.some.injEq, exists_eq_left']
    exact hlang' w

/-! ## Section 2: Certified Non-Context-Free Witness `{ a^n b^n c^n | n ≥ 0 }` -/

/-- Three-symbol terminal alphabet `{a, b, c}` for the canonical non-context-free witness. -/
inductive ABCSym : Type where | a | b | c deriving DecidableEq, Repr

/-- Five nonterminals for the aligned `LL(1)` linear conjunctive grammar of `{a^n b^n c^n}`. -/
inductive ABCNT : Type where | S | A | D | C | B deriving DecidableEq, Repr

/-- Aligned `LL(1)` linear conjunctive grammar defining `{ a^n b^n c^n | n ≥ 0 }` (aligned form
    of Olkhovsky–Okhotin Example 1):
    `S → ε | a A & a C c`, `A → a A | b D c`, `D → b D c | ε`,
    `C → a C c | b B`, `B → b B | ε`. -/
def abcGrammar : LCGGrammar ABCSym ABCNT :=
  ⟨[.a, .b, .c], by decide, [.S, .A, .D, .C, .B], by decide, .S, by decide,
    [⟨.S, .term []⟩, ⟨.S, .conj [⟨[.a], .A, []⟩, ⟨[.a], .C, [.c]⟩]⟩,
     ⟨.A, .conj [⟨[.a], .A, []⟩]⟩, ⟨.A, .conj [⟨[.b], .D, [.c]⟩]⟩,
     ⟨.D, .conj [⟨[.b], .D, [.c]⟩]⟩, ⟨.D, .term []⟩,
     ⟨.C, .conj [⟨[.a], .C, [.c]⟩]⟩, ⟨.C, .conj [⟨[.b], .B, []⟩]⟩,
     ⟨.B, .conj [⟨[.b], .B, []⟩]⟩, ⟨.B, .term []⟩],
    fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [RuleWF]⟩

/-- Predictive `LL(1)` parsing table for `abcGrammar`. -/
def abcTable : LLTable ABCSym ABCNT
  | .S, [] => some (.term [])
  | .S, [.a] => some (.conj [⟨[.a], .A, []⟩, ⟨[.a], .C, [.c]⟩])
  | .A, [.a] => some (.conj [⟨[.a], .A, []⟩])
  | .A, [.b] => some (.conj [⟨[.b], .D, [.c]⟩])
  | .D, [.b] => some (.conj [⟨[.b], .D, [.c]⟩])
  | .D, [.c] => some (.term [])
  | .C, [.a] => some (.conj [⟨[.a], .C, [.c]⟩])
  | .C, [.b] => some (.conj [⟨[.b], .B, []⟩])
  | .B, [.b] => some (.conj [⟨[.b], .B, []⟩])
  | .B, [.c] => some (.term [])
  | _, _ => none

/-- Helper extracting the leading symbol of a valid conjunction subtree from an aligned head. -/
private theorem validChildren_head_sym {Sym N : Type} {G : LCGGrammar Sym N}
    {c0 : Conjunct Sym N} {cs0 : List (Conjunct Sym N)} {w : List Sym}
    {ch : LCGTreeList Sym N} {sym : Sym}
    (hch : ValidChildren G (c0 :: cs0) w ch) (hl : c0.left = [sym]) :
    ∃ tail, w = sym :: tail := by
  cases ch with
  | nil => cases hch
  | cons u0 _ =>
      have hsp := hch.2.2.1; rw [hl] at hsp
      exact ⟨u0.yield ++ c0.right, by simpa using hsp.symm⟩

/-- `abcGrammar` is aligned (`Definition 5`). -/
theorem abcGrammar_aligned : IsAligned abcGrammar := by
  intro r hr; simp only [abcGrammar, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · trivial
  · exact ⟨by decide, .a, fun c hc => by simp at hc; rcases hc with rfl | rfl <;> rfl⟩
  · exact ⟨by decide, .a, fun c hc => by simp at hc; exact hc ▸ rfl⟩
  · exact ⟨by decide, .b, fun c hc => by simp at hc; exact hc ▸ rfl⟩
  · exact ⟨by decide, .b, fun c hc => by simp at hc; exact hc ▸ rfl⟩
  · trivial
  · exact ⟨by decide, .a, fun c hc => by simp at hc; exact hc ▸ rfl⟩
  · exact ⟨by decide, .b, fun c hc => by simp at hc; exact hc ▸ rfl⟩
  · exact ⟨by decide, .b, fun c hc => by simp at hc; exact hc ▸ rfl⟩
  · trivial

/-- Follower invariant for every subtree of a valid `abcGrammar` parse tree rooted at `S`. -/
private def abcFollowOk : ABCNT → List ABCSym → Prop
  | .S, r => r = [] | .A, r => r = []
  | .D, r => ∃ r', r = .c :: r' | .C, r => ∃ r', r = .c :: r' | .B, r => ∃ r', r = .c :: r'

/-- Every subtree occurrence in `abcGrammar` preserves `abcFollowOk`. -/
private theorem abcFollowOk_occ {t sub : LCGParseTree ABCSym ABCNT} {l r : List ABCSym}
    (hv : ValidTree abcGrammar t) (hocc : SubtreeOcc t l r sub) :
    ∀ r_top, abcFollowOk t.root r_top → abcFollowOk sub.root (r ++ r_top) := by
  induction hocc with
  | here t => intro r_top h; simpa using h
  | @step nt cs w ch c child sub_i l_i r_i hpair _ ih =>
      intro r_top htop; simp only [LCGParseTree.root] at htop
      rcases hv with ⟨hrule, _, hch⟩; rcases validChildren_childPair hch hpair with ⟨hcval, hcr, _, hc_mem⟩
      have hstep : abcFollowOk child.root (c.right ++ r_top) := by
        rw [hcr]; simp only [abcGrammar, List.mem_cons, List.not_mem_nil, LCGRule.mk.injEq,
          LCGRHS.conj.injEq, reduceCtorEq, and_false, or_false, false_or] at hrule
        rcases hrule with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_mem
          cases hc_mem with
          | inl h => subst h; simpa [abcFollowOk] using htop
          | inr h => subst h; exact ⟨r_top, rfl⟩
        · simp at hc_mem; subst hc_mem; simpa [abcFollowOk] using htop
        · simp at hc_mem; subst hc_mem; exact ⟨r_top, rfl⟩
        · simp at hc_mem; subst hc_mem; exact ⟨r_top, rfl⟩
        · simp at hc_mem; subst hc_mem; exact ⟨r_top, rfl⟩
        · simp at hc_mem; subst hc_mem; simpa [abcFollowOk] using htop
        · simp at hc_mem; subst hc_mem; simpa [abcFollowOk] using htop
      simpa [List.append_assoc] using ih hcval (c.right ++ r_top) hstep

/-- `abcGrammar` with `abcTable` is a certified aligned `LL(1)` linear conjunctive grammar. -/
theorem abcGrammar_aligned_ll1 : IsAlignedLL1 abcGrammar abcTable := by
  refine ⟨abcGrammar_aligned, ⟨?_, ?_⟩⟩
  · intro nt x rhs ht; cases nt <;> cases x with
    | nil => simp [abcTable] at ht <;> (rcases ht with rfl; simp [abcGrammar])
    | cons s rest => cases rest with
      | nil => cases s <;> simp [abcTable] at ht <;> (rcases ht with rfl; simp [abcGrammar])
      | cons _ _ => simp [abcTable] at ht
  · intro t l r sub hv hroot hocc
    have hsubv := (subtreeOcc_props hv hocc).1
    have hfol : abcFollowOk sub.root r := by simpa using abcFollowOk_occ hv hocc [] (by rw [hroot]; rfl)
    cases sub with
    | term nt y =>
        simp only [ValidTree, abcGrammar, List.mem_cons, List.not_mem_nil, LCGRule.mk.injEq,
          LCGRHS.term.injEq, reduceCtorEq, and_false, or_false, false_or] at hsubv
        rcases hsubv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · simp only [abcFollowOk, LCGParseTree.root] at hfol; subst hfol; rfl
        · rcases hfol with ⟨_, rfl⟩; rfl
        · rcases hfol with ⟨_, rfl⟩; rfl
    | conj nt cs w ch =>
        rcases hsubv with ⟨hrule, _, hch⟩
        simp only [abcGrammar, List.mem_cons, List.not_mem_nil, LCGRule.mk.injEq,
          LCGRHS.conj.injEq, reduceCtorEq, and_false, or_false, false_or] at hrule
        rcases hrule with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (rcases validChildren_head_sym hch rfl with ⟨_, rfl⟩; rfl)

/-- The binary-encoded non-context-free language `{a^n b^n c^n}` lies in `Hart78.InLogSpace`. -/
theorem abcGrammar_in_logspace : InLogSpace (encodedLangAligned abcGrammar abcTable) :=
  olkhovsky21_aligned_ll1_in_logspace abcGrammar_aligned_ll1.2

/-- Executable `by decide` positive witnesses for `abcGrammar`: `ε`, `abc`, `aabbcc`, `aaabbbccc`,
    and the binary encoding of `aabbcc` are accepted. -/
theorem abcGrammar_positive_witnesses :
    succinctParserAccepts abcGrammar abcTable [] = true ∧
    succinctParserAccepts abcGrammar abcTable [.a, .b, .c] = true ∧
    succinctParserAccepts abcGrammar abcTable [.a, .a, .b, .b, .c, .c] = true ∧
    succinctParserAccepts abcGrammar abcTable [.a, .a, .a, .b, .b, .b, .c, .c, .c] = true ∧
    encodedLangAligned abcGrammar abcTable (encodeString abcGrammar [.a, .a, .b, .b, .c, .c]) = true := by decide

/-- Executable `by decide` negative witnesses for `abcGrammar`:
    `ab`, `abcc`, `aabbc`, `abbc`, `aabcc` are rejected. -/
theorem abcGrammar_negative_witnesses :
    succinctParserAccepts abcGrammar abcTable [.a, .b] = false ∧
    succinctParserAccepts abcGrammar abcTable [.a, .b, .c, .c] = false ∧
    succinctParserAccepts abcGrammar abcTable [.a, .a, .b, .b, .c] = false ∧
    succinctParserAccepts abcGrammar abcTable [.a, .b, .b, .c] = false ∧
    succinctParserAccepts abcGrammar abcTable [.a, .a, .b, .c, .c] = false := by decide

/-- Helper: rejection by `succinctParserAccepts` implies `¬ InLang G w` for aligned `LL(1)` `G`. -/
private theorem not_inLang_of_accepts_false {Sym N : Type} [DecidableEq Sym] [DecidableEq N]
    {G : LCGGrammar Sym N} {tbl : LLTable Sym N} (h : IsAlignedLL1 G tbl) {w : List Sym}
    (hf : succinctParserAccepts G tbl w = false) : ¬ InLang G w := fun hm => by
  have ht := (succinctParserAccepts_iff_inLang h.1 h.2 w).mpr hm; rw [hf] at ht; cases ht

/-- Semantic bridge witness: `aabbcc ∈ L(abcGrammar)` and `aabbc ∉ L(abcGrammar)`. -/
theorem abcGrammar_semantic_witness :
    InLang abcGrammar [.a, .a, .b, .b, .c, .c] ∧ ¬ InLang abcGrammar [.a, .a, .b, .b, .c] :=
  ⟨(succinctParserAccepts_iff_inLang abcGrammar_aligned_ll1.1 abcGrammar_aligned_ll1.2 _).mp
    abcGrammar_positive_witnesses.2.2.1,
   not_inLang_of_accepts_false abcGrammar_aligned_ll1 abcGrammar_negative_witnesses.2.2.1⟩

/-! ## Section 3: Four Certified Negative Controls for Guarded Succinct Parsing -/

/-- Four-symbol alphabet `{a, b, c, d}` shared by all four parser soundness negative controls. -/
inductive NCSym : Type where | a | b | c | d deriving DecidableEq, Repr

/-- Two-nonterminal set `{S, A}` shared by all four negative-control grammars. -/
inductive NCNT : Type where | S | A deriving DecidableEq, Repr

/-- **Negative Control 1a (`"ab"`, Guard 1a):** `S → a` defining `L = {"a"}`. -/
def singleAGrammar : LCGGrammar NCSym NCNT :=
  ⟨[.a, .b], by decide, [.S], by decide, .S, by decide, [⟨.S, .term [.a]⟩],
    fun r hr => by simp at hr; subst hr; simp [RuleWF]⟩

/-- `LL(1)` table for `singleAGrammar`. -/
def singleATable : LLTable NCSym NCNT
  | .S, [.a] => some (.term [.a])
  | _, _ => none

/-- `singleAGrammar` is aligned `LL(1)`. -/
theorem singleAGrammar_aligned_ll1 : IsAlignedLL1 singleAGrammar singleATable := by
  refine ⟨fun r hr => by simp [singleAGrammar] at hr; subst hr; trivial, ⟨?_, ?_⟩⟩
  · intro nt x rhs ht; cases nt <;> cases x with
    | nil => simp [singleATable] at ht
    | cons s rest => cases rest with
      | nil => cases s <;> simp [singleATable] at ht <;> (rcases ht with rfl; simp [singleAGrammar])
      | cons _ _ => simp [singleATable] at ht
  · intro t l r sub hv _ hocc; have hsubv := (subtreeOcc_props hv hocc).1; cases sub with
    | term nt y =>
        simp only [ValidTree, singleAGrammar, List.mem_singleton, LCGRule.mk.injEq,
          LCGRHS.term.injEq] at hsubv
        rcases hsubv with ⟨rfl, rfl⟩; rfl
    | conj _ _ _ _ => simp [ValidTree, singleAGrammar] at hsubv

/-- Guard 1a (`i + |y| + vlen = n`) accepts `"a"` and rejects `"ab"` (`by decide`), hence
    `"ab" ∉ L(singleAGrammar)`. -/
theorem negative_control_ab :
    succinctParserAccepts singleAGrammar singleATable [.a] = true ∧
    succinctParserAccepts singleAGrammar singleATable [.a, .b] = false ∧
    ¬ InLang singleAGrammar [.a, .b] :=
  ⟨by decide, by decide, not_inLang_of_accepts_false singleAGrammar_aligned_ll1 (by decide)⟩

/-- **Negative Control 1b (`"dabc"`, Guard 1b):** `S → d A c, A → a` defining `L = {"dac"}`. -/
def dacGrammar : LCGGrammar NCSym NCNT :=
  ⟨[.a, .b, .c, .d], by decide, [.S, .A], by decide, .S, by decide,
    [⟨.S, .conj [⟨[.d], .A, [.c]⟩]⟩, ⟨.A, .term [.a]⟩],
    fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                   rcases hr with rfl | rfl <;> simp [RuleWF]⟩

/-- `LL(1)` table for `dacGrammar`. -/
def dacTable : LLTable NCSym NCNT
  | .S, [.d] => some (.conj [⟨[.d], .A, [.c]⟩])
  | .A, [.a] => some (.term [.a])
  | _, _ => none

/-- `dacGrammar` is aligned `LL(1)`. -/
theorem dacGrammar_aligned_ll1 : IsAlignedLL1 dacGrammar dacTable := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro r hr; simp only [dacGrammar, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by decide, .d, fun c hc => by simp at hc; exact hc ▸ rfl⟩
    · trivial
  · intro nt x rhs ht; cases nt <;> cases x with
    | nil => simp [dacTable] at ht
    | cons s rest => cases rest with
      | nil => cases s <;> simp [dacTable] at ht <;> (rcases ht with rfl; simp [dacGrammar])
      | cons _ _ => simp [dacTable] at ht
  · intro t l r sub hv _ hocc; have hsubv := (subtreeOcc_props hv hocc).1; cases sub with
    | term nt y =>
        simp only [ValidTree, dacGrammar, List.mem_cons, List.not_mem_nil, LCGRule.mk.injEq,
          LCGRHS.term.injEq, reduceCtorEq, and_false, or_false, false_or] at hsubv
        rcases hsubv with ⟨rfl, rfl⟩; rfl
    | conj nt cs w ch =>
        rcases hsubv with ⟨hrule, _, hch⟩
        simp only [dacGrammar, List.mem_cons, List.not_mem_nil, LCGRule.mk.injEq,
          LCGRHS.conj.injEq, reduceCtorEq, and_false, or_false] at hrule
        rcases hrule with ⟨rfl, rfl⟩; rcases validChildren_head_sym hch rfl with ⟨_, rfl⟩; rfl

/-- Guard 1b (`i + |y| + vlen = n`) accepts `"dac"` and rejects `"dabc"` (`by decide`), hence
    `"dabc" ∉ L(dacGrammar)`. -/
theorem negative_control_dabc :
    succinctParserAccepts dacGrammar dacTable [.d, .a, .c] = true ∧
    succinctParserAccepts dacGrammar dacTable [.d, .a, .b, .c] = false ∧
    ¬ InLang dacGrammar [.d, .a, .b, .c] :=
  ⟨by decide, by decide, not_inLang_of_accepts_false dacGrammar_aligned_ll1 (by decide)⟩

/-- **Negative Control 3 (`"aaaabbbb"`, Guard 3):**
    `S → ε | a A b & a A b b & a A b b b`, `A → a A | ε` (`|N| = 2`).
    On non-member `"aaaabbbb"`, `unguardedSuccinctStep` generates `3 > 2 = |N|` pairs while Guard 3
    rejects at slot collision in `≤ |N|` slots. -/
def overflowGrammar : LCGGrammar NCSym NCNT :=
  ⟨[.a, .b], by decide, [.S, .A], by decide, .S, by decide,
    [⟨.S, .term []⟩,
     ⟨.S, .conj [⟨[.a], .A, [.b]⟩, ⟨[.a], .A, [.b, .b]⟩, ⟨[.a], .A, [.b, .b, .b]⟩]⟩,
     ⟨.A, .conj [⟨[.a], .A, []⟩]⟩, ⟨.A, .term []⟩],
    fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                   rcases hr with rfl | rfl | rfl | rfl <;> simp [RuleWF]⟩

/-- `LL(1)` table for `overflowGrammar`. -/
def overflowTable : LLTable NCSym NCNT
  | .S, [] => some (.term [])
  | .S, [.a] => some (.conj [⟨[.a], .A, [.b]⟩, ⟨[.a], .A, [.b, .b]⟩, ⟨[.a], .A, [.b, .b, .b]⟩])
  | .A, [.a] => some (.conj [⟨[.a], .A, []⟩])
  | .A, [.b] => some (.term [])
  | _, _ => none

/-- Helper: every valid `A`-tree of `overflowGrammar` yields only `.a` symbols. -/
private theorem overflow_A_only_a {t : LCGParseTree NCSym NCNT}
    (hv : ValidTree overflowGrammar t) (hr : t.root = .A) : ∀ s ∈ t.yield, s = .a := by
  have hterm : ∀ {nt y}, ValidTree overflowGrammar (.term nt y) → nt = .A → ∀ s ∈ y, s = .a := by
    intro nt y hv' hnt; subst hnt
    simp only [ValidTree, overflowGrammar, List.mem_cons, List.not_mem_nil, LCGRule.mk.injEq,
      LCGRHS.term.injEq, reduceCtorEq, true_and, and_false, false_and, or_false, false_or] at hv'
    subst hv'; intro _ hs; cases hs
  have aux : ∀ n t, t.height ≤ n → ValidTree overflowGrammar t → t.root = .A →
      ∀ s ∈ t.yield, s = .a := fun n => by
    induction n with
    | zero => intro t hle hv hr; cases t with
      | term _ _ => exact hterm hv hr
      | conj _ _ _ _ => simp [LCGParseTree.height] at hle
    | succ n ih => intro t hle hv hr; cases t with
      | term _ _ => exact hterm hv hr
      | conj _ cs w ch =>
          rcases hv with ⟨hrule, _, hch⟩; simp only [LCGParseTree.root] at hr; subst hr
          simp only [overflowGrammar, List.mem_cons, List.not_mem_nil, LCGRule.mk.injEq,
            LCGRHS.conj.injEq, reduceCtorEq, true_and, and_false, false_and, or_false, false_or] at hrule
          subst hrule; cases ch with
          | nil => cases hch
          | cons u0 _ =>
              rcases hch with ⟨hu, hur, hsp, _⟩
              have hh : u0.height ≤ n := by
                simp only [LCGParseTree.height, LCGTreeList.maxHeight] at hle
                exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_of_succ_le_succ hle)
              intro s hs; change s ∈ w at hs; rw [← hsp] at hs
              simp only [List.append_nil, List.cons_append, List.nil_append, List.mem_cons] at hs
              cases hs with | inl h => exact h | inr hsu => exact ih u0 hh hu hur s hsu
  exact aux t.height t (Nat.le_refl _) hv hr

/-- `overflowGrammar` is a certified aligned `LL(1)` grammar (defining `L = {""}`). -/
theorem overflowGrammar_aligned_ll1 : IsAlignedLL1 overflowGrammar overflowTable := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro r hr; simp only [overflowGrammar, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · trivial
    · exact ⟨by decide, .a, fun c hc => by simp at hc; rcases hc with rfl | rfl | rfl <;> rfl⟩
    · exact ⟨by decide, .a, fun c hc => by simp at hc; subst hc; rfl⟩
    · trivial
  · intro nt x rhs ht; cases nt <;> cases x with
    | nil => simp [overflowTable] at ht <;> (rcases ht with rfl; simp [overflowGrammar])
    | cons s rest => cases rest with
      | nil => cases s <;> simp [overflowTable] at ht <;> (rcases ht with rfl; simp [overflowGrammar])
      | cons _ _ => simp [overflowTable] at ht
  · intro t l r sub hv hroot hocc; cases t with
    | term _ _ =>
        simp only [LCGParseTree.root] at hroot; subst hroot
        simp only [ValidTree, overflowGrammar, List.mem_cons, List.not_mem_nil, LCGRule.mk.injEq,
          LCGRHS.term.injEq, reduceCtorEq, true_and, and_false, false_and, or_false] at hv
        subst hv; cases hocc; rfl
    | conj _ cs w ch =>
        exfalso; simp only [LCGParseTree.root] at hroot; subst hroot
        rcases hv with ⟨hrule, _, hch⟩
        simp only [overflowGrammar, List.mem_cons, List.not_mem_nil, LCGRule.mk.injEq,
          LCGRHS.conj.injEq, reduceCtorEq, true_and, and_false, false_and, or_false, false_or] at hrule
        subst hrule; cases ch with
        | nil => cases hch
        | cons u1 ch1 => cases ch1 with
          | nil => cases hch.2.2.2
          | cons u2 _ =>
              rcases hch with ⟨hu1, hr1, hsp1, _, _, hsp2, _⟩
              have heq : [.a] ++ u1.yield ++ [.b] = [.a] ++ u2.yield ++ [.b, .b] :=
                hsp1.trans hsp2.symm
              have h3 := append_cancel_right (show u1.yield ++ [.b] = (u2.yield ++ [.b]) ++ [.b]
                by simpa [List.append_assoc] using (List.cons.inj heq).2)
              cases overflow_A_only_a hu1 hr1 .b (by rw [h3]; simp)

/-- Guard 3 negative control (`"aaaabbbb"`):
    `unguardedSuccinctStep` from `[(.S, 0)]` explodes to cardinality `3 > 2 = |N|`, while
    `succinctParserAccepts` rejects `"aaaabbbb"` within `≤ |N|` slots (`by decide`). -/
theorem negative_control_aaaabbbb :
    (unguardedSuccinctStep overflowTable [.a, .a, .a, .a, .b, .b, .b, .b] 0 [(.S, 0)]).map
        List.length = some 3 ∧
    3 > overflowGrammar.nonterms.length ∧
    succinctParserAccepts overflowGrammar overflowTable [.a, .a, .a, .a, .b, .b, .b, .b] = false ∧
    succinctParserAccepts overflowGrammar overflowTable [] = true := by
  decide

/-- **Negative Control 2 (`"a"`, Guard 2 overlap):** `S → a A a, A → ε` defining `L = {"aa"}`. -/
def overlapGrammar : LCGGrammar NCSym NCNT :=
  ⟨[.a], by decide, [.S, .A], by decide, .S, by decide,
    [⟨.S, .conj [⟨[.a], .A, [.a]⟩]⟩, ⟨.A, .term []⟩],
    fun r hr => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                   rcases hr with rfl | rfl <;> simp [RuleWF]⟩

/-- `LL(1)` table for `overlapGrammar`. -/
def overlapTable : LLTable NCSym NCNT
  | .S, [.a] => some (.conj [⟨[.a], .A, [.a]⟩])
  | .A, [.a] => some (.term [])
  | _, _ => none

/-- `overlapGrammar` is aligned `LL(1)`. -/
theorem overlapGrammar_aligned_ll1 : IsAlignedLL1 overlapGrammar overlapTable := by
  refine ⟨?_, ⟨?_, ?_⟩⟩
  · intro r hr; simp only [overlapGrammar, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by decide, .a, fun c hc => by simp at hc; subst hc; rfl⟩
    · trivial
  · intro nt x rhs ht; cases nt <;> cases x with
    | nil => simp [overlapTable] at ht
    | cons s rest => cases rest with
      | nil => cases s <;> simp [overlapTable] at ht <;> (rcases ht with rfl; simp [overlapGrammar])
      | cons _ _ => simp [overlapTable] at ht
  · intro t l r sub hv hroot hocc; cases t with
    | term _ _ => simp only [LCGParseTree.root] at hroot; subst hroot; simp [ValidTree, overlapGrammar] at hv
    | conj _ cs w ch =>
        simp only [LCGParseTree.root] at hroot; subst hroot; rcases hv with ⟨hrule, _, hch⟩
        simp only [overlapGrammar, List.mem_cons, List.not_mem_nil, LCGRule.mk.injEq,
          LCGRHS.conj.injEq, reduceCtorEq, true_and, and_false, or_false] at hrule
        subst hrule; cases ch with
        | nil => cases hch
        | cons u0 ch0 =>
            rcases hch with ⟨hu0, hr0, hsp0, hch0⟩; cases ch0 with
            | cons _ _ => cases hch0
            | nil => cases hocc with
              | here _ => rw [show w = .a :: (u0.yield ++ [.a]) by simpa using hsp0.symm]; rfl
              | step hpair hocc_u => cases hpair with
                | tail hp => cases hp
                | head => cases u0 with
                  | conj _ _ _ _ =>
                      simp only [LCGParseTree.root] at hr0; subst hr0; simp [ValidTree, overlapGrammar] at hu0
                  | term _ _ =>
                      simp only [LCGParseTree.root] at hr0; subst hr0
                      simp only [ValidTree, overlapGrammar, List.mem_cons, List.not_mem_nil, LCGRule.mk.injEq,
                        LCGRHS.term.injEq, reduceCtorEq, true_and, and_false, or_false, false_or] at hu0
                      subst hu0; cases hocc_u; rfl

/-- Guard 2 (`i + 1 + |v'| + vlen ≤ n`) accepts `"aa"` and rejects overlapping `"a"` (`by decide`),
    hence `"a" ∉ L(overlapGrammar)`. -/
theorem negative_control_overlap_a :
    succinctParserAccepts overlapGrammar overlapTable [.a, .a] = true ∧
    succinctParserAccepts overlapGrammar overlapTable [.a] = false ∧
    ¬ InLang overlapGrammar [.a] :=
  ⟨by decide, by decide, not_inLang_of_accepts_false overlapGrammar_aligned_ll1 (by decide)⟩

end PNP.OlkhovskyO21LLConjunctiveAtlas
