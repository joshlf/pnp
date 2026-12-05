/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import PNP.Greib73BinaryDyckAndGNFCore

/-!
# Greibach's Hardest Context-Free Language `L₀` and GNF-to-Homomorphism Compiler

This module constructs Sheila A. Greibach's universal hardest context-free language `L₀` over
the 6-symbol alphabet `{ (, ), [, ], c, d }` (together with its ε-inclusive and binary-encoded
variants) and proves the exact bidirectional simulation of every strict Greibach Normal Form
grammar via a single letter-to-word homomorphism (`doi:10.1137/0202025`, Section 2).

## Main Results

1. **Definition of `hardestCFL` (`L₀`):**
   - A word `w` over `G73Sym` lies in `hardestCFL` iff `w = u₁ d u₂ d ⋯ uₙ d` (`n ≥ 1`), where
     each `d`-free block `uᵢ` admits a `c`-delimited choice `xᵢ c yᵢ c zᵢ` (`yᵢ ∈ Dyck₂Sym*`)
     such that `[ · y₁ y₂ ⋯ yₙ ∈ Dyck₂`.
2. **Context-Freeness of `L₀` (`greib73_hardestCFL_isCFL`):**
   - Explicit 4-nonterminal, 13-production CFG `hardestCFL_cfg` generating `hardestCFL` exactly
     (`hardestCFL_cfg_accepts_iff`), plus `IsCFL` proofs for `hardestCFLWithEps`, `hardestCFLBin`,
     and `hardestCFLBinWithEps`.
3. **Greibach's GNF-to-Homomorphism Compiler (`compileGNFToHom`):**
   - Prefix-free unary-with-sentinel bracket encoding `openNTCode` / `closeNTCode` of nonterminals,
     mapping the start symbol to the single bracket `[`.
   - Exact stack-frame cancellation lemmas and bidirectional simulation
     `greib73_mem_gnf_iff_hom_mem_hardestCFL`:
     `G.accepts w ↔ hardestCFL (homWord (compileGNFToHom G) w)`.
-/

namespace PNP.Greib73HardestCFLConstructionCore

open PNP.Greib73BinaryDyckAndGNFCore

/-! ## Section 1: Definition of Greibach's Hardest Context-Free Language `L₀` -/

/-- A `d`-free block `u` admits bracket alternative `y` if `u = x c y c z` with `x, z` free of `d`. -/
def IsChoiceBlock (u : List G73Sym) (y : List Dyck2Sym) : Prop :=
  ∃ x z : List G73Sym,
    NoDelimD x ∧ NoDelimD z ∧
    u = x ++ [.sepC] ++ y.map Dyck2Sym.toG73 ++ [.sepC] ++ z

/-- Every valid choice block is free of the block delimiter `delimD`. -/
theorem noDelimD_of_isChoiceBlock {u : List G73Sym} {y : List Dyck2Sym}
    (h : IsChoiceBlock u y) : NoDelimD u := by
  rcases h with ⟨x, z, hx, hz, rfl⟩
  intro s hs
  simp only [List.mem_append, List.mem_singleton] at hs
  rcases hs with (((h1 | rfl) | h2) | rfl) | h3
  · exact hx s h1
  · decide
  · exact noDelimD_map_toG73 y s h2
  · decide
  · exact hz s h3

/-- Choice-block selection from `encodeChoices alts` holds iff `y ∈ alts`. -/
theorem isChoiceBlock_encodeChoices_iff (alts : List (List Dyck2Sym)) (y : List Dyck2Sym) :
    IsChoiceBlock (encodeChoices alts) y ↔ y ∈ alts := by
  constructor
  · rintro ⟨x, z, _, _, heq⟩
    exact (choice_mem_encodeChoices_iff alts y).mp ⟨x, z, heq⟩
  · intro hy
    obtain ⟨x, z, heq⟩ := (choice_mem_encodeChoices_iff alts y).mpr hy
    have hall := noDelimD_encodeChoices alts
    refine ⟨x, z, ?_, ?_, heq⟩
    · intro s hs
      apply hall s
      rw [heq]; simp [hs]
    · intro s hs
      apply hall s
      rw [heq]; simp [hs]

/-- Greibach's universal hardest context-free language `L₀ ⊆ { (, ), [, ], c, d }*`.
    A word `w` lies in `hardestCFL` iff it decomposes into `n ≥ 1` `d`-terminated blocks
    `u₁ d ⋯ uₙ d` with `c`-delimited bracket choices `y₁, …, yₙ` satisfying
    `[ · y₁ ⋯ yₙ ∈ Dyck₂`. -/
def hardestCFL (w : List G73Sym) : Prop :=
  ∃ (blocks : List (List G73Sym)) (ys : List (List Dyck2Sym))
    (hlen : blocks.length = ys.length),
    blocks ≠ [] ∧
    (∀ (i : Nat) (hi : i < blocks.length),
      IsChoiceBlock (blocks[i]'hi) (ys[i]'(hlen ▸ hi))) ∧
    w = blocks.flatMap (fun u => u ++ [.delimD]) ∧
    Dyck2 (.openB .brack :: ys.flatten)

/-- The `ε`-inclusive variant `L₀ ∪ {ε}` of Greibach's hardest CFL. -/
def hardestCFLWithEps (w : List G73Sym) : Prop :=
  w = [] ∨ hardestCFL w

/-- Binary-alphabet (`{false, true}`) encoding of Greibach's hardest CFL via the fixed-width
    3-bit prefix-free code `binEncodeSym`. -/
def hardestCFLBin (u : List Bool) : Prop :=
  homImage binEncodeSym hardestCFL u

/-- Binary-alphabet (`{false, true}`) encoding of `L₀ ∪ {ε}`. -/
def hardestCFLBinWithEps (u : List Bool) : Prop :=
  homImage binEncodeSym hardestCFLWithEps u

/-- The empty word does not belong to `hardestCFL`. -/
theorem not_hardestCFL_nil : ¬ hardestCFL [] := by
  rintro ⟨blocks, _, _, hne, _, hw, _⟩
  cases blocks with
  | nil => exact hne rfl
  | cons u rest =>
    simp only [List.flatMap_cons] at hw
    have hlen := congrArg List.length hw
    simp at hlen

/-- `hardestCFL` is recovered exactly as the inverse binary-code image of `hardestCFLBin`. -/
theorem hardestCFL_iff_binEncodeWord (w : List G73Sym) :
    hardestCFL w ↔ hardestCFLBin (binEncodeWord w) := by
  constructor
  · intro hw
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w', hw', heq⟩
    have hww' : w' = w := binEncodeWord_injective heq
    rwa [← hww']

/-- `hardestCFLWithEps` is recovered exactly as the inverse binary-code image of
    `hardestCFLBinWithEps`. -/
theorem hardestCFLWithEps_iff_binEncodeWord (w : List G73Sym) :
    hardestCFLWithEps w ↔ hardestCFLBinWithEps (binEncodeWord w) := by
  constructor
  · intro hw
    exact ⟨w, hw, rfl⟩
  · rintro ⟨w', hw', heq⟩
    have hww' : w' = w := binEncodeWord_injective heq
    rwa [← hww']

/-! ## Section 2: Explicit Context-Free Grammar for `L₀` (`greib73_hardestCFL_isCFL`) -/

/-- The 4 nonterminals of `hardestCFL_cfg`. -/
inductive HardestNT where
  -- Start symbol `S → J c D ] D c J d`.
  | startS
  -- Interleaved `Dyck₂` nonterminal `D → B | ( D ) | [ D ] | D D`.
  | dyckD
  -- Block-boundary bridge nonterminal `B → ε | c J d J c B`.
  | bridgeB
  -- `d`-free junk string nonterminal `J → ε | s J` (`s ≠ d`).
  | junkJ
  deriving DecidableEq, Repr

instance : Fintype HardestNT where
  elems := {.startS, .dyckD, .bridgeB, .junkJ}
  complete x := by cases x <;> simp

/-- Explicit 4-nonterminal, 13-production CFG recognizing `hardestCFL` exactly. -/
def hardestCFL_cfg : G73CFG HardestNT G73Sym where
  start := .startS
  rules :=
    [ (.startS, [.nonterm .junkJ, .term .sepC, .nonterm .dyckD, .term .rBrack,
                 .nonterm .dyckD, .term .sepC, .nonterm .junkJ, .term .delimD]),
      (.dyckD, [.nonterm .bridgeB]),
      (.dyckD, [.term .lParen, .nonterm .dyckD, .term .rParen]),
      (.dyckD, [.term .lBrack, .nonterm .dyckD, .term .rBrack]),
      (.dyckD, [.nonterm .dyckD, .nonterm .dyckD]),
      (.bridgeB, []),
      (.bridgeB, [.term .sepC, .nonterm .junkJ, .term .delimD, .nonterm .junkJ,
                  .term .sepC, .nonterm .bridgeB]),
      (.junkJ, []),
      (.junkJ, [.term .lParen, .nonterm .junkJ]),
      (.junkJ, [.term .rParen, .nonterm .junkJ]),
      (.junkJ, [.term .lBrack, .nonterm .junkJ]),
      (.junkJ, [.term .rBrack, .nonterm .junkJ]),
      (.junkJ, [.term .sepC, .nonterm .junkJ]) ]

/-- Inductive predicate for a sequence of zero or more block-boundary bridges `c z d x c`. -/
inductive IsBridge : List G73Sym → Prop where
  -- Zero bridges.
  | nil : IsBridge []
  -- Prepend one bridge `c z d x c` (`z, x` free of `d`).
  | cons {z x rest : List G73Sym} :
      NoDelimD z → NoDelimD x → IsBridge rest →
      IsBridge (.sepC :: z ++ [.delimD] ++ x ++ [.sepC] ++ rest)

/-- Concatenation of bridges is a bridge. -/
theorem isBridge_append {u v : List G73Sym} (hu : IsBridge u) (hv : IsBridge v) :
    IsBridge (u ++ v) := by
  induction hu with
  | nil => simpa using hv
  | cons hz hx _ ih =>
    simpa [List.append_assoc] using IsBridge.cons hz hx ih

/-- `Interleave Y w` holds when `w` is obtained from `Y : List Dyck2Sym` by inserting zero or
    more block-boundary bridges before, between, or after symbols of `Y`. -/
inductive Interleave : List Dyck2Sym → List G73Sym → Prop where
  -- Empty bracket list interleaved with any bridge sequence.
  | nil {w : List G73Sym} : IsBridge w → Interleave [] w
  -- Leading bridge `u`, bracket `b`, and interleaved tail `v`.
  | cons {b : Dyck2Sym} {Y : List Dyck2Sym} {u v : List G73Sym} :
      IsBridge u → Interleave Y v → Interleave (b :: Y) (u ++ [b.toG73] ++ v)

/-- Prepending a bridge preserves `Interleave Y`. -/
theorem interleave_prepend_bridge {Y : List Dyck2Sym} {u w : List G73Sym}
    (hu : IsBridge u) (hw : Interleave Y w) : Interleave Y (u ++ w) := by
  cases hw with
  | nil hb => exact Interleave.nil (isBridge_append hu hb)
  | cons hb hrest =>
    simpa [List.append_assoc] using Interleave.cons (isBridge_append hu hb) hrest

/-- Concatenation of interleaved bracket sequences. -/
theorem interleave_append {Y1 Y2 : List Dyck2Sym} {w1 w2 : List G73Sym}
    (h1 : Interleave Y1 w1) (h2 : Interleave Y2 w2) :
    Interleave (Y1 ++ Y2) (w1 ++ w2) := by
  induction h1 with
  | nil hb => exact interleave_prepend_bridge hb h2
  | cons hb _ ih =>
    simpa [List.append_assoc] using Interleave.cons hb ih

/-- A plain embedded bracket word satisfies `Interleave Y (Y.map toG73)`. -/
theorem interleave_self (Y : List Dyck2Sym) : Interleave Y (Y.map Dyck2Sym.toG73) := by
  induction Y with
  | nil => exact Interleave.nil IsBridge.nil
  | cons b rest ih =>
    simpa using Interleave.cons IsBridge.nil ih

/-- Splitting an interleaved concatenation `Y1 ++ Y2`. -/
theorem interleave_append_iff {Y1 Y2 : List Dyck2Sym} {w : List G73Sym} :
    Interleave (Y1 ++ Y2) w ↔
      ∃ w1 w2, w = w1 ++ w2 ∧ Interleave Y1 w1 ∧ Interleave Y2 w2 := by
  constructor
  · intro h
    induction Y1 generalizing w with
    | nil => exact ⟨[], w, rfl, Interleave.nil IsBridge.nil, h⟩
    | cons b rest ih =>
      cases h with
      | cons hb hrest =>
        obtain ⟨w1, w2, rfl, h1, h2⟩ := ih hrest
        exact ⟨_ ++ [b.toG73] ++ w1, w2, by simp [List.append_assoc],
          Interleave.cons hb h1, h2⟩
  · rintro ⟨w1, w2, rfl, h1, h2⟩
    exact interleave_append h1 h2

/-- Compositional lifting of a nonterminal semantic invariant `P` to sentential forms. -/
def SentMeaning {N T : Type} (P : N → List T → Prop) :
    List (G73Symb N T) → List T → Prop
  | [], w => w = []
  | .term a :: rest, w => ∃ w', w = a :: w' ∧ SentMeaning P rest w'
  | .nonterm A :: rest, w => ∃ u v, w = u ++ v ∧ P A u ∧ SentMeaning P rest v

/-- General compositional soundness lemma for any `G73CFG`. -/
theorem derivesSeq_sound_of_rules {N T : Type} {G : G73CFG N T} (P : N → List T → Prop)
    (hrules : ∀ A rhs w, (A, rhs) ∈ G.rules → SentMeaning P rhs w → P A w)
    {α : List (G73Symb N T)} {w : List T} (h : DerivesSeq G α w) :
    SentMeaning P α w := by
  induction h with
  | nil => rfl
  | cons_term _ ih => exact ⟨_, rfl, ih⟩
  | cons_nonterm hr _ _ ih1 ih2 => exact ⟨_, _, rfl, hrules _ _ _ hr ih1, ih2⟩

/-- Semantic invariant for the 4 nonterminals of `hardestCFL_cfg`. -/
def hardestNTMeaning : HardestNT → List G73Sym → Prop
  | .junkJ, w => NoDelimD w
  | .bridgeB, w => IsBridge w
  | .dyckD, w => ∃ Y, Dyck2 Y ∧ Interleave Y w
  | .startS, w =>
      ∃ x1 zn Y1 Y2 w1 w2,
        NoDelimD x1 ∧ NoDelimD zn ∧ Dyck2 Y1 ∧ Dyck2 Y2 ∧
        Interleave Y1 w1 ∧ Interleave Y2 w2 ∧
        w = x1 ++ [.sepC] ++ w1 ++ [.rBrack] ++ w2 ++ [.sepC] ++ zn ++ [.delimD]

/-- Soundness of `hardestCFL_cfg`: every derivation from nonterminal `X` satisfies
    `hardestNTMeaning X`. -/
theorem hardestCFL_cfg_sound {X : HardestNT} {w : List G73Sym}
    (h : hardestCFL_cfg.Derives X w) : hardestNTMeaning X w := by
  have hsent := derivesSeq_sound_of_rules hardestNTMeaning (fun A rhs w hr hm => by
    simp only [hardestCFL_cfg, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hr
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rcases hm with ⟨x1, r1, rfl, hx1, r2, rfl, w1, r3, rfl, ⟨Y1, hY1, hw1⟩,
        r4, rfl, w2, r5, rfl, ⟨Y2, hY2, hw2⟩, r6, rfl, zn, r7, rfl, hzn, r8, rfl, hnil⟩
      subst hnil
      exact ⟨x1, zn, Y1, Y2, w1, w2, hx1, hzn, hY1, hY2, hw1, hw2, by simp [List.append_assoc]⟩
    · rcases hm with ⟨u, v, rfl, hu, hnil⟩
      subst hnil
      exact ⟨[], Dyck2.nil, Interleave.nil (by simpa [hardestNTMeaning] using hu)⟩
    · rcases hm with ⟨r1, rfl, u, r2, rfl, ⟨Y, hY, hu⟩, r3, rfl, hnil⟩
      subst hnil
      refine ⟨.openB .paren :: Y ++ [.closeB .paren], Dyck2.wrap .paren hY, ?_⟩
      have hclose : Interleave [.closeB .paren] [.rParen] := by
        simpa [Dyck2Sym.toG73] using Interleave.cons IsBridge.nil (Interleave.nil IsBridge.nil)
      have htail := interleave_append hu hclose
      simpa [Dyck2Sym.toG73, List.append_assoc] using Interleave.cons IsBridge.nil htail
    · rcases hm with ⟨r1, rfl, u, r2, rfl, ⟨Y, hY, hu⟩, r3, rfl, hnil⟩
      subst hnil
      refine ⟨.openB .brack :: Y ++ [.closeB .brack], Dyck2.wrap .brack hY, ?_⟩
      have hclose : Interleave [.closeB .brack] [.rBrack] := by
        simpa [Dyck2Sym.toG73] using Interleave.cons IsBridge.nil (Interleave.nil IsBridge.nil)
      have htail := interleave_append hu hclose
      simpa [Dyck2Sym.toG73, List.append_assoc] using Interleave.cons IsBridge.nil htail
    · rcases hm with ⟨u, r1, rfl, ⟨Y1, hY1, hu⟩, v, r2, rfl, ⟨Y2, hY2, hv⟩, hnil⟩
      subst hnil
      exact ⟨Y1 ++ Y2, Dyck2.append hY1 hY2, by simpa using interleave_append hu hv⟩
    · subst hm; exact IsBridge.nil
    · rcases hm with ⟨r1, rfl, z, r2, rfl, hz, r3, rfl, x, r4, rfl, hx, r5, rfl,
        b, r6, rfl, hb, hnil⟩
      subst hnil
      simpa [hardestNTMeaning, List.append_assoc] using IsBridge.cons hz hx hb
    · subst hm; intro _ hs; cases hs
    · rcases hm with ⟨r1, rfl, u, r2, rfl, hu, hnil⟩
      subst hnil
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hu'
      · decide
      · exact hu s (by simpa using hu')
    · rcases hm with ⟨r1, rfl, u, r2, rfl, hu, hnil⟩
      subst hnil
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hu'
      · decide
      · exact hu s (by simpa using hu')
    · rcases hm with ⟨r1, rfl, u, r2, rfl, hu, hnil⟩
      subst hnil
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hu'
      · decide
      · exact hu s (by simpa using hu')
    · rcases hm with ⟨r1, rfl, u, r2, rfl, hu, hnil⟩
      subst hnil
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hu'
      · decide
      · exact hu s (by simpa using hu')
    · rcases hm with ⟨r1, rfl, u, r2, rfl, hu, hnil⟩
      subst hnil
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hu'
      · decide
      · exact hu s (by simpa using hu')) h
  rcases hsent with ⟨u, v, rfl, hu, hnil⟩
  subst hnil
  simpa using hu

/-- Completeness of `junkJ`: every `d`-free word is derived by `.junkJ`. -/
theorem hardestCFL_cfg_junkJ_complete {w : List G73Sym} (hw : NoDelimD w) :
    hardestCFL_cfg.Derives .junkJ w := by
  induction w with
  | nil =>
    exact derives_iff.mpr ⟨[], by simp [hardestCFL_cfg], DerivesSeq.nil⟩
  | cons s rest ih =>
    have hs : s ≠ .delimD := hw s (List.mem_cons_self ..)
    have hrest : NoDelimD rest := fun t ht => hw t (List.mem_cons_of_mem s ht)
    cases s with
    | lParen =>
      exact derives_iff.mpr ⟨[.term .lParen, .nonterm .junkJ], by simp [hardestCFL_cfg],
        DerivesSeq.cons_term (ih hrest)⟩
    | rParen =>
      exact derives_iff.mpr ⟨[.term .rParen, .nonterm .junkJ], by simp [hardestCFL_cfg],
        DerivesSeq.cons_term (ih hrest)⟩
    | lBrack =>
      exact derives_iff.mpr ⟨[.term .lBrack, .nonterm .junkJ], by simp [hardestCFL_cfg],
        DerivesSeq.cons_term (ih hrest)⟩
    | rBrack =>
      exact derives_iff.mpr ⟨[.term .rBrack, .nonterm .junkJ], by simp [hardestCFL_cfg],
        DerivesSeq.cons_term (ih hrest)⟩
    | sepC =>
      exact derives_iff.mpr ⟨[.term .sepC, .nonterm .junkJ], by simp [hardestCFL_cfg],
        DerivesSeq.cons_term (ih hrest)⟩
    | delimD => exact (hs rfl).elim

/-- Completeness of `bridgeB`: every bridge sequence is derived by `.bridgeB`. -/
theorem hardestCFL_cfg_bridgeB_complete {w : List G73Sym} (hw : IsBridge w) :
    hardestCFL_cfg.Derives .bridgeB w := by
  induction hw with
  | nil =>
    exact derives_iff.mpr ⟨[], by simp [hardestCFL_cfg], DerivesSeq.nil⟩
  | @cons z x rest hz hx _ ih =>
    have h1 := hardestCFL_cfg_junkJ_complete hz
    have h2 := hardestCFL_cfg_junkJ_complete hx
    have hseq : DerivesSeq hardestCFL_cfg
        [.term .sepC, .nonterm .junkJ, .term .delimD, .nonterm .junkJ,
         .term .sepC, .nonterm .bridgeB]
        (.sepC :: z ++ [.delimD] ++ x ++ [.sepC] ++ rest) := by
      have ha := derivesSeq_append h2 (DerivesSeq.cons_term (a := .sepC) ih)
      have hb := derivesSeq_append h1 (DerivesSeq.cons_term (a := .delimD) ha)
      simpa [List.append_assoc] using DerivesSeq.cons_term (a := .sepC) hb
    exact derives_iff.mpr ⟨_, by simp [hardestCFL_cfg], hseq⟩

/-- Completeness of `dyckD`: every bridge-interleaved `Dyck₂` word is derived by `.dyckD`. -/
theorem hardestCFL_cfg_dyckD_complete {Y : List Dyck2Sym} {w : List G73Sym}
    (hY : Dyck2 Y) (hw : Interleave Y w) : hardestCFL_cfg.Derives .dyckD w := by
  induction hY generalizing w with
  | nil =>
    cases hw with
    | nil hb =>
      exact derives_iff.mpr ⟨[.nonterm .bridgeB], by simp [hardestCFL_cfg],
        hardestCFL_cfg_bridgeB_complete hb⟩
  | @wrap k Y' hY' ih =>
    cases hw with
    | @cons _ _ u v hu hrest =>
      obtain ⟨w1, w2, rfl, hw1, hw2⟩ := interleave_append_iff.mp hrest
      cases hw2 with
      | @cons _ _ u2 v2 hu2 hv2 =>
        cases hv2 with
        | nil hv2b =>
          have hmid : Interleave Y' (w1 ++ u2) := by
            have := interleave_append hw1 (Interleave.nil hu2)
            simpa using this
          have hDu : hardestCFL_cfg.Derives .dyckD u :=
            derives_iff.mpr ⟨[.nonterm .bridgeB], by simp [hardestCFL_cfg],
              hardestCFL_cfg_bridgeB_complete hu⟩
          have hDv : hardestCFL_cfg.Derives .dyckD v2 :=
            derives_iff.mpr ⟨[.nonterm .bridgeB], by simp [hardestCFL_cfg],
              hardestCFL_cfg_bridgeB_complete hv2b⟩
          have hDmid : hardestCFL_cfg.Derives .dyckD (w1 ++ u2) := ih hmid
          have hWrap : hardestCFL_cfg.Derives .dyckD
              ([(Dyck2Sym.openB k).toG73] ++ (w1 ++ u2) ++ [(Dyck2Sym.closeB k).toG73]) := by
            cases k with
            | paren =>
              have hseq := derivesSeq_append hDmid (DerivesSeq.cons_term (a := .rParen) DerivesSeq.nil)
              exact derives_iff.mpr ⟨[.term .lParen, .nonterm .dyckD, .term .rParen],
                by simp [hardestCFL_cfg],
                (by simpa [Dyck2Sym.toG73, List.append_assoc] using
                  DerivesSeq.cons_term (a := .lParen) hseq)⟩
            | brack =>
              have hseq := derivesSeq_append hDmid (DerivesSeq.cons_term (a := .rBrack) DerivesSeq.nil)
              exact derives_iff.mpr ⟨[.term .lBrack, .nonterm .dyckD, .term .rBrack],
                by simp [hardestCFL_cfg],
                (by simpa [Dyck2Sym.toG73, List.append_assoc] using
                  DerivesSeq.cons_term (a := .lBrack) hseq)⟩
          have hD12 : hardestCFL_cfg.Derives .dyckD
              (u ++ ([(Dyck2Sym.openB k).toG73] ++ (w1 ++ u2) ++ [(Dyck2Sym.closeB k).toG73])) :=
            derives_iff.mpr ⟨[.nonterm .dyckD, .nonterm .dyckD], by simp [hardestCFL_cfg],
              derivesSeq_append hDu hWrap⟩
          have hDall : hardestCFL_cfg.Derives .dyckD
              ((u ++ ([(Dyck2Sym.openB k).toG73] ++ (w1 ++ u2) ++ [(Dyck2Sym.closeB k).toG73])) ++ v2) :=
            derives_iff.mpr ⟨[.nonterm .dyckD, .nonterm .dyckD], by simp [hardestCFL_cfg],
              derivesSeq_append hD12 hDv⟩
          simpa [List.append_assoc] using hDall
  | @append Y1 Y2 _ _ ih1 ih2 =>
    obtain ⟨w1, w2, rfl, h1, h2⟩ := interleave_append_iff.mp hw
    exact derives_iff.mpr ⟨[.nonterm .dyckD, .nonterm .dyckD], by simp [hardestCFL_cfg],
      derivesSeq_append (ih1 h1) (ih2 h2)⟩

/-- Helper converting a bridge sequence surrounded by `x₁ c p ⋯ c zₙ d` into choice blocks. -/
private theorem bridge_to_choiceBlocks {b : List G73Sym} (hb : IsBridge b) :
    ∀ (x1 zn : List G73Sym) (p : List Dyck2Sym), NoDelimD x1 → NoDelimD zn →
      ∃ (blocks : List (List G73Sym)) (ys : List (List Dyck2Sym))
        (hlen : blocks.length = ys.length),
        blocks ≠ [] ∧
        (∀ (i : Nat) (hi : i < blocks.length),
          IsChoiceBlock (blocks[i]'hi) (ys[i]'(hlen ▸ hi))) ∧
        x1 ++ [.sepC] ++ p.map Dyck2Sym.toG73 ++ b ++ [.sepC] ++ zn ++ [.delimD] =
          blocks.flatMap (fun u => u ++ [.delimD]) ∧
        ys.flatten = p := by
  induction hb with
  | nil =>
    intro x1 zn p hx1 hzn
    refine ⟨[x1 ++ [.sepC] ++ p.map Dyck2Sym.toG73 ++ [.sepC] ++ zn], [p],
      rfl, List.cons_ne_nil _ _, ?_, by simp [List.append_assoc], by simp⟩
    intro i hi
    have hi0 : i = 0 := by simpa using hi
    subst hi0
    exact ⟨x1, zn, hx1, hzn, rfl⟩
  | @cons z1 x2 rest hz1 hx2 _ ih =>
    intro x1 zn p hx1 hzn
    obtain ⟨bs', ys', hlen', hne', hcb', hw', hflat'⟩ := ih x2 zn [] hx2 hzn
    let b0 := x1 ++ [.sepC] ++ p.map Dyck2Sym.toG73 ++ [.sepC] ++ z1
    refine ⟨b0 :: bs', p :: ys', by simp [hlen'], List.cons_ne_nil _ _, ?_, ?_, by simp [hflat']⟩
    · intro i hi
      cases i with
      | zero => exact ⟨x1, z1, hx1, hz1, rfl⟩
      | succ j => exact hcb' j (by simpa using hi)
    · simp only [List.flatMap_cons, ← hw', b0, List.map_nil, List.append_nil]
      simp [List.append_assoc]

/-- Helper converting an interleaved bracket sequence into choice blocks. -/
private theorem interleave_to_choiceBlocks {Y : List Dyck2Sym} {wMid : List G73Sym}
    (h : Interleave Y wMid) :
    ∀ (x1 zn : List G73Sym) (p : List Dyck2Sym), NoDelimD x1 → NoDelimD zn →
      ∃ (blocks : List (List G73Sym)) (ys : List (List Dyck2Sym))
        (hlen : blocks.length = ys.length),
        blocks ≠ [] ∧
        (∀ (i : Nat) (hi : i < blocks.length),
          IsChoiceBlock (blocks[i]'hi) (ys[i]'(hlen ▸ hi))) ∧
        x1 ++ [.sepC] ++ p.map Dyck2Sym.toG73 ++ wMid ++ [.sepC] ++ zn ++ [.delimD] =
          blocks.flatMap (fun u => u ++ [.delimD]) ∧
        ys.flatten = p ++ Y := by
  induction h with
  | nil hb =>
    intro x1 zn p hx1 hzn
    simpa using bridge_to_choiceBlocks hb x1 zn p hx1 hzn
  | @cons b Y' u v hu _ ih =>
    induction hu with
    | nil =>
      intro x1 zn p hx1 hzn
      obtain ⟨bs, ys, hlen, hne, hcb, hw, hflat⟩ := ih x1 zn (p ++ [b]) hx1 hzn
      refine ⟨bs, ys, hlen, hne, hcb, ?_, by simpa [List.append_assoc] using hflat⟩
      simpa [List.map_append, List.append_assoc] using hw
    | @cons z1 x2 u' hz1 hx2 _ ihu =>
      intro x1 zn p hx1 hzn
      obtain ⟨bs', ys', hlen', hne', hcb', hw', hflat'⟩ := ihu x2 zn [] hx2 hzn
      let b0 := x1 ++ [.sepC] ++ p.map Dyck2Sym.toG73 ++ [.sepC] ++ z1
      refine ⟨b0 :: bs', p :: ys', by simp [hlen'], List.cons_ne_nil _ _, ?_, ?_,
        by simpa using hflat'⟩
      · intro i hi
        cases i with
        | zero => exact ⟨x1, z1, hx1, hz1, rfl⟩
        | succ j => exact hcb' j (by simpa using hi)
      · simp only [List.flatMap_cons, ← hw', b0, List.map_nil, List.append_nil]
        simp [List.append_assoc]

/-- Helper converting a nonempty list of choice blocks into the `startS` interleaved form. -/
private theorem choiceBlocks_to_interleave :
    ∀ (blocks : List (List G73Sym)) (ys : List (List Dyck2Sym))
      (hlen : blocks.length = ys.length),
      blocks ≠ [] →
      (∀ (i : Nat) (hi : i < blocks.length),
        IsChoiceBlock (blocks[i]'hi) (ys[i]'(hlen ▸ hi))) →
      ∃ x1 zn wMid, NoDelimD x1 ∧ NoDelimD zn ∧ Interleave ys.flatten wMid ∧
        blocks.flatMap (fun u => u ++ [.delimD]) =
          x1 ++ [.sepC] ++ wMid ++ [.sepC] ++ zn ++ [.delimD] := by
  intro blocks
  induction blocks with
  | nil => intro _ _ hne; exact (hne rfl).elim
  | cons u rest ih =>
    intro ys hlen _ hcb
    cases ys with
    | nil => simp at hlen
    | cons y ys' =>
      obtain ⟨x1, z1, hx1, hz1, hu⟩ := hcb 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at hu
      cases rest with
      | nil =>
        cases ys' with
        | cons _ _ => simp at hlen
        | nil =>
          refine ⟨x1, z1, y.map Dyck2Sym.toG73, hx1, hz1, by simpa using interleave_self y, ?_⟩
          simp [hu, List.append_assoc]
      | cons u2 rest2 =>
        have hlen' : (u2 :: rest2).length = ys'.length := by simpa using hlen
        have hcb' : ∀ (i : Nat) (hi : i < (u2 :: rest2).length),
            IsChoiceBlock ((u2 :: rest2)[i]'hi) (ys'[i]'(hlen' ▸ hi)) :=
          fun i hi => hcb (i + 1) (Nat.succ_lt_succ hi)
        obtain ⟨x2, zn, wTail, hx2, hzn, hintTail, hflatTail⟩ :=
          ih ys' hlen' (List.cons_ne_nil _ _) hcb'
        let br : List G73Sym := [.sepC] ++ z1 ++ [.delimD] ++ x2 ++ [.sepC]
        have hbr : IsBridge br := by
          simpa [br, List.append_assoc] using IsBridge.cons hz1 hx2 IsBridge.nil
        have hint : Interleave (y ++ ys'.flatten) (y.map Dyck2Sym.toG73 ++ br ++ wTail) := by
          have h1 := interleave_self y
          have h2 := interleave_prepend_bridge hbr hintTail
          simpa [List.append_assoc] using interleave_append h1 h2
        refine ⟨x1, zn, y.map Dyck2Sym.toG73 ++ br ++ wTail, hx1, hzn, by simpa using hint, ?_⟩
        simp only [List.flatMap_cons, hflatTail, hu, br]
        simp [List.append_assoc]

/-- Exact language equivalence: `hardestCFL_cfg` accepts `w` iff `hardestCFL w`. -/
theorem hardestCFL_cfg_accepts_iff (w : List G73Sym) :
    hardestCFL_cfg.accepts w ↔ hardestCFL w := by
  constructor
  · intro hacc
    obtain ⟨x1, zn, Y1, Y2, w1, w2, hx1, hzn, hY1, hY2, hw1, hw2, rfl⟩ :=
      hardestCFL_cfg_sound hacc
    have hmid : Interleave (Y1 ++ [.closeB .brack] ++ Y2) (w1 ++ [.rBrack] ++ w2) := by
      have hclose : Interleave [.closeB .brack] [.rBrack] := by
        simpa [Dyck2Sym.toG73] using Interleave.cons IsBridge.nil (Interleave.nil IsBridge.nil)
      simpa [List.append_assoc] using interleave_append (interleave_append hw1 hclose) hw2
    obtain ⟨blocks, ys, hlen, hne, hcb, hflatw, hflaty⟩ :=
      interleave_to_choiceBlocks hmid x1 zn [] hx1 hzn
    refine ⟨blocks, ys, hlen, hne, hcb, by simpa [List.append_assoc] using hflatw, ?_⟩
    rw [hflaty, List.nil_append]
    exact (dyck2_open_brack_iff _).mpr ⟨Y1, Y2, rfl, hY1, hY2⟩
  · rintro ⟨blocks, ys, hlen, hne, hcb, rfl, hdyck⟩
    obtain ⟨x1, zn, wMid, hx1, hzn, hmid, hflatw⟩ :=
      choiceBlocks_to_interleave blocks ys hlen hne hcb
    obtain ⟨Y1, Y2, hYeq, hY1, hY2⟩ := (dyck2_open_brack_iff ys.flatten).mp hdyck
    rw [hYeq] at hmid
    obtain ⟨wLeft, w2, rfl, hwLeft, hw2⟩ := interleave_append_iff.mp hmid
    obtain ⟨w1, wMidB, rfl, hw1, hwB⟩ := interleave_append_iff.mp hwLeft
    cases hwB with
    | @cons _ _ uB vB huB hvB =>
      cases hvB with
      | nil hvBb =>
        have hw1' : Interleave Y1 (w1 ++ uB) := by
          simpa using interleave_append hw1 (Interleave.nil huB)
        have hw2' : Interleave Y2 (vB ++ w2) := interleave_prepend_bridge hvBb hw2
        have hJx1 := hardestCFL_cfg_junkJ_complete hx1
        have hJzn := hardestCFL_cfg_junkJ_complete hzn
        have hD1 := hardestCFL_cfg_dyckD_complete hY1 hw1'
        have hD2 := hardestCFL_cfg_dyckD_complete hY2 hw2'
        have hseq : DerivesSeq hardestCFL_cfg
            [.nonterm .junkJ, .term .sepC, .nonterm .dyckD, .term .rBrack,
             .nonterm .dyckD, .term .sepC, .nonterm .junkJ, .term .delimD]
            (x1 ++ [.sepC] ++ (w1 ++ uB) ++ [.rBrack] ++ (vB ++ w2) ++ [.sepC] ++ zn ++ [.delimD]) := by
          have s1 := derivesSeq_append hJzn (DerivesSeq.cons_term (a := .delimD) DerivesSeq.nil)
          have s2 := derivesSeq_append hD2 (DerivesSeq.cons_term (a := .sepC) s1)
          have s3 := derivesSeq_append hD1 (DerivesSeq.cons_term (a := .rBrack) s2)
          have s4 := derivesSeq_append hJx1 (DerivesSeq.cons_term (a := .sepC) s3)
          simpa [List.append_assoc] using s4
        rw [hflatw]
        exact derives_iff.mpr ⟨[.nonterm .junkJ, .term .sepC, .nonterm .dyckD, .term .rBrack,
            .nonterm .dyckD, .term .sepC, .nonterm .junkJ, .term .delimD],
          by simp [hardestCFL_cfg],
          (by simpa [Dyck2Sym.toG73, List.append_assoc] using hseq)⟩

/-- Greibach's hardest language `L₀` is unconditionally context-free. -/
theorem greib73_hardestCFL_isCFL : IsCFL hardestCFL :=
  isCFL_congr hardestCFL_cfg_accepts_iff (isCFL_of_fintype hardestCFL_cfg)

/-- Explicit CFG for `hardestCFLWithEps = L₀ ∪ {ε}`, adding a single ε-production to `startS`. -/
def hardestCFLWithEps_cfg : G73CFG (Option HardestNT) G73Sym where
  start := none
  rules :=
    (none, []) ::
    (none, [.nonterm (some .startS)]) ::
    hardestCFL_cfg.rules.map fun (A, rhs) => (some A, rhs.map (G73Symb.mapNT some))

/-- `hardestCFLWithEps_cfg` accepts `w` iff `hardestCFLWithEps w`. -/
theorem hardestCFLWithEps_cfg_accepts_iff (w : List G73Sym) :
    hardestCFLWithEps_cfg.accepts w ↔ hardestCFLWithEps w := by
  have hsub : ∀ α w, DerivesSeq hardestCFLWithEps_cfg (α.map (G73Symb.mapNT some)) w ↔
      DerivesSeq hardestCFL_cfg α w := by
    intro α w
    constructor
    · intro h
      suffices ∀ β w, DerivesSeq hardestCFLWithEps_cfg β w →
          ∀ α, β = α.map (G73Symb.mapNT some) → DerivesSeq hardestCFL_cfg α w from
        this _ _ h α rfl
      intro β w hb
      induction hb with
      | nil =>
        intro α hα; cases α with | nil => exact DerivesSeq.nil | cons _ _ => simp at hα
      | cons_term _ ih =>
        intro α hα; cases α with
        | nil => simp at hα
        | cons s rest =>
          cases s with
          | nonterm _ => simp [G73Symb.mapNT] at hα
          | term a =>
            simp only [List.map_cons, G73Symb.mapNT, List.cons.injEq, G73Symb.term.injEq] at hα
            rcases hα with ⟨rfl, rfl⟩
            exact DerivesSeq.cons_term (ih rest rfl)
      | cons_nonterm hr _ _ ih1 ih2 =>
        intro α hα; cases α with
        | nil => simp at hα
        | cons s rest =>
          cases s with
          | term _ => simp [G73Symb.mapNT] at hα
          | nonterm A =>
            simp only [List.map_cons, G73Symb.mapNT, List.cons.injEq, G73Symb.nonterm.injEq] at hα
            rcases hα with ⟨rfl, rfl⟩
            simp only [hardestCFLWithEps_cfg, List.mem_cons, List.mem_map, Prod.mk.injEq] at hr
            rcases hr with ⟨habs, _⟩ | ⟨habs, _⟩ | ⟨⟨A', rhs'⟩, hr', hA', hrhs'⟩
            · cases habs
            · cases habs
            · cases hA'
              exact DerivesSeq.cons_nonterm hr' (ih1 rhs' hrhs'.symm) (ih2 rest rfl)
    · intro h
      induction h with
      | nil => exact DerivesSeq.nil
      | cons_term _ ih => exact DerivesSeq.cons_term ih
      | @cons_nonterm A rhs _ _ _ hr _ _ ih1 ih2 =>
        have hr' : (some A, rhs.map (G73Symb.mapNT some)) ∈ hardestCFLWithEps_cfg.rules := by
          simp only [hardestCFLWithEps_cfg, List.mem_cons, List.mem_map]
          exact Or.inr (Or.inr ⟨(A, rhs), hr, rfl⟩)
        exact DerivesSeq.cons_nonterm hr' ih1 ih2
  constructor
  · intro hacc
    obtain ⟨rhs, hr, hrhs⟩ := derives_iff.mp hacc
    simp only [hardestCFLWithEps_cfg, List.mem_cons, List.mem_map, Prod.mk.injEq] at hr
    rcases hr with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨⟨_, _⟩, _, habs, _⟩
    · cases hrhs; exact Or.inl rfl
    · have h0 : hardestCFL_cfg.accepts w := (hsub [.nonterm .startS] w).mp hrhs
      exact Or.inr ((hardestCFL_cfg_accepts_iff w).mp h0)
    · cases habs
  · rintro (rfl | hw)
    · exact derives_iff.mpr ⟨[], by simp [hardestCFLWithEps_cfg], DerivesSeq.nil⟩
    · have h0 : hardestCFL_cfg.accepts w := (hardestCFL_cfg_accepts_iff w).mpr hw
      exact derives_iff.mpr ⟨[.nonterm (some .startS)], by simp [hardestCFLWithEps_cfg],
        (hsub [.nonterm .startS] w).mpr h0⟩

/-- `hardestCFLWithEps = L₀ ∪ {ε}` is unconditionally context-free. -/
theorem greib73_hardestCFLWithEps_isCFL : IsCFL hardestCFLWithEps :=
  isCFL_congr hardestCFLWithEps_cfg_accepts_iff (isCFL_of_fintype hardestCFLWithEps_cfg)

/-- The binary-encoded hardest language `hardestCFLBin ⊆ {0, 1}*` is context-free. -/
theorem greib73_hardestCFLBin_isCFL : IsCFL hardestCFLBin :=
  homImage_preserves_cfl binEncodeSym greib73_hardestCFL_isCFL

/-- The binary-encoded ε-inclusive hardest language `hardestCFLBinWithEps ⊆ {0, 1}*` is
    context-free. -/
theorem greib73_hardestCFLBinWithEps_isCFL : IsCFL hardestCFLBinWithEps :=
  homImage_preserves_cfl binEncodeSym greib73_hardestCFLWithEps_isCFL

/-! ## Section 3: Greibach's GNF-to-Homomorphism Compiler (`compileGNFToHom`) -/

/-- Unique natural-number index for each nonterminal of a `GNFGrammar`, mapping `G.start ↦ 0`
    and every other nonterminal `A` injectively into `ℕ \ {0}`. -/
def ntCodeIdx {k : Nat} {T : Type} (G : GNFGrammar (Fin k) T) (A : Fin k) : Nat :=
  if A = G.start then 0 else A.val + 1

/-- `ntCodeIdx` maps the start nonterminal to `0`. -/
@[simp] theorem ntCodeIdx_start {k : Nat} {T : Type} (G : GNFGrammar (Fin k) T) :
    ntCodeIdx G G.start = 0 := by
  simp [ntCodeIdx]

/-- `ntCodeIdx G` is injective on `Fin k`. -/
theorem ntCodeIdx_injective {k : Nat} {T : Type} (G : GNFGrammar (Fin k) T) :
    Function.Injective (ntCodeIdx G) := by
  intro A B h
  unfold ntCodeIdx at h
  by_cases hA : A = G.start <;> by_cases hB : B = G.start
  · exact hA.trans hB.symm
  · simp [hA, hB] at h
  · simp [hA, hB] at h
  · simp only [hA, hB, ite_false] at h
    exact Fin.ext (by omega)

/-- Opening bracket code for nonterminal index `m`: `[ (ᵐ`.
    For `m = 0` (the start symbol), `openNTCode 0 = [ '[' ]`. -/
def openNTCode (m : Nat) : List Dyck2Sym :=
  .openB .brack :: List.replicate m (.openB .paren)

/-- Matching closing bracket code for nonterminal index `m`: `)ᵐ ]`. -/
def closeNTCode (m : Nat) : List Dyck2Sym :=
  List.replicate m (.closeB .paren) ++ [.closeB .brack]

/-- Stack frame pushed onto `dyck2Run` by `openNTCode m`: `m` `.paren` entries above `.brack`. -/
def stackFrame (m : Nat) : List BracketKind :=
  List.replicate m .paren ++ [.brack]

/-- Pushing `m` copies of `(` onto `stk` prepends `m` copies of `.paren`. -/
theorem dyck2Run_replicate_openParen (m : Nat) (stk : List BracketKind) :
    dyck2Run stk (List.replicate m (.openB .paren)) =
      some (List.replicate m .paren ++ stk) := by
  induction m generalizing stk with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, dyck2Run, dyck2Step]
    rw [ih (.paren :: stk)]
    congr 1
    rw [← List.replicate_succ, List.replicate_succ', List.append_assoc]
    rfl

/-- Pushing `openNTCode m` onto `stk` prepends `stackFrame m`. -/
theorem dyck2Run_openNTCode (m : Nat) (stk : List BracketKind) :
    dyck2Run stk (openNTCode m) = some (stackFrame m ++ stk) := by
  simp only [openNTCode, dyck2Run, dyck2Step, dyck2Run_replicate_openParen, stackFrame,
    List.append_assoc, List.singleton_append]

/-- Popping `m` copies of `)` from `List.replicate m .paren ++ stk` leaves `stk`. -/
theorem dyck2Run_replicate_closeParen_eq (m : Nat) (stk : List BracketKind) :
    dyck2Run (List.replicate m .paren ++ stk) (List.replicate m (.closeB .paren)) = some stk := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [List.replicate_succ, List.cons_append, dyck2Run, dyck2Step, ite_true]
    exact ih

/-- Running `closeNTCode m` on a matching top frame `stackFrame m ++ stk` cleanly pops it. -/
theorem dyck2Run_closeNTCode_eq (m : Nat) (stk : List BracketKind) :
    dyck2Run (stackFrame m ++ stk) (closeNTCode m) = some stk := by
  simp only [closeNTCode, stackFrame, dyck2Run_append, List.append_assoc]
  rw [dyck2Run_replicate_closeParen_eq]
  simp [dyck2Run, dyck2Step]

/-- Running `closeNTCode m` on an empty stack fails (`none`). -/
theorem dyck2Run_closeNTCode_nil (m : Nat) :
    dyck2Run [] (closeNTCode m) = none := by
  cases m with
  | zero => rfl
  | succ m => rfl

/-- Running `closeNTCode m₁` on a mismatched top frame `stackFrame m₂ ++ stk` (`m₁ ≠ m₂`)
    fails (`none`). -/
theorem dyck2Run_closeNTCode_ne {m₁ m₂ : Nat} (hne : m₁ ≠ m₂) (stk : List BracketKind) :
    dyck2Run (stackFrame m₂ ++ stk) (closeNTCode m₁) = none := by
  induction m₁ generalizing m₂ with
  | zero =>
    cases m₂ with
    | zero => exact (hne rfl).elim
    | succ m₂ =>
      simp [closeNTCode, stackFrame, dyck2Run, dyck2Step, List.replicate_succ]
  | succ m₁ ih =>
    cases m₂ with
    | zero =>
      simp [closeNTCode, stackFrame, dyck2Run, dyck2Step, List.replicate_succ]
    | succ m₂ =>
      simp only [closeNTCode, stackFrame, List.replicate_succ, List.cons_append,
        dyck2Run, dyck2Step, ite_true]
      exact ih (by omega)

/-- Encode a GNF nonterminal stack `α = [B₁, …, Bₜ]` (top-to-bottom) as a `Dyck₂` stack. -/
def encodeGNFStack {k : Nat} {T : Type} (G : GNFGrammar (Fin k) T) :
    List (Fin k) → List BracketKind
  | [] => []
  | A :: rest => stackFrame (ntCodeIdx G A) ++ encodeGNFStack G rest

/-- Pushing `bs.reverse.flatMap (fun B => openNTCode (ntCodeIdx G B))` onto
    `encodeGNFStack G rest` yields `encodeGNFStack G (bs ++ rest)`. -/
theorem dyck2Run_push_nonterms {k : Nat} {T : Type} (G : GNFGrammar (Fin k) T)
    (bs : List (Fin k)) (stk : List BracketKind) :
    dyck2Run stk (bs.reverse.flatMap fun B => openNTCode (ntCodeIdx G B)) =
      some (encodeGNFStack G bs ++ stk) := by
  induction bs generalizing stk with
  | nil => rfl
  | cons B rest ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, dyck2Run_append]
    rw [ih stk, Option.bind_some, dyck2Run_openNTCode]
    simp [encodeGNFStack, List.append_assoc]

/-- Encode one GNF rule `A → a bs` as the Dyck-2 string `close(A) ++ open(bs.reverse)`. -/
def encodeGNFRule {k : Nat} {T : Type} (G : GNFGrammar (Fin k) T)
    (A : Fin k) (bs : List (Fin k)) : List Dyck2Sym :=
  closeNTCode (ntCodeIdx G A) ++ bs.reverse.flatMap (fun B => openNTCode (ntCodeIdx G B))

/-- Executing `encodeGNFRule G A bs` on `encodeGNFStack G (A :: rest)` replaces `A` by `bs`. -/
theorem dyck2Run_encodeGNFRule_eq {k : Nat} {T : Type} (G : GNFGrammar (Fin k) T)
    (A : Fin k) (bs rest : List (Fin k)) :
    dyck2Run (encodeGNFStack G (A :: rest)) (encodeGNFRule G A bs) =
      some (encodeGNFStack G (bs ++ rest)) := by
  have happ : encodeGNFStack G (bs ++ rest) = encodeGNFStack G bs ++ encodeGNFStack G rest := by
    induction bs with
    | nil => rfl
    | cons B bs' ih => simp [encodeGNFStack, ih, List.append_assoc]
  simp only [encodeGNFRule, encodeGNFStack, dyck2Run_append]
  rw [dyck2Run_closeNTCode_eq, Option.bind_some, dyck2Run_push_nonterms, happ]

/-- Executing `encodeGNFRule G A bs` on a mismatched stack head `C ≠ A` fails (`none`). -/
theorem dyck2Run_encodeGNFRule_ne {k : Nat} {T : Type} (G : GNFGrammar (Fin k) T)
    {A C : Fin k} (hne : A ≠ C) (bs rest : List (Fin k)) :
    dyck2Run (encodeGNFStack G (C :: rest)) (encodeGNFRule G A bs) = none := by
  simp only [encodeGNFRule, encodeGNFStack, dyck2Run_append]
  have hidx : ntCodeIdx G A ≠ ntCodeIdx G C := fun h => hne (ntCodeIdx_injective G h)
  rw [dyck2Run_closeNTCode_ne hidx]
  rfl

/-- Executing `encodeGNFRule G A bs` on the empty stack fails (`none`). -/
theorem dyck2Run_encodeGNFRule_nil {k : Nat} {T : Type} (G : GNFGrammar (Fin k) T)
    (A : Fin k) (bs : List (Fin k)) :
    dyck2Run [] (encodeGNFRule G A bs) = none := by
  simp only [encodeGNFRule, dyck2Run_append, dyck2Run_closeNTCode_nil]
  rfl

/-- All encoded alternatives for terminal `a` in GNF grammar `G`. -/
def altsForTerm {k : Nat} {T : Type} [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (a : T) : List (List Dyck2Sym) :=
  (G.rules.filter fun r => decide (r.2.1 = a)).map fun r => encodeGNFRule G r.1 r.2.2

/-- Membership characterization for `altsForTerm G a`. -/
theorem mem_altsForTerm_iff {k : Nat} {T : Type} [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (a : T) (y : List Dyck2Sym) :
    y ∈ altsForTerm G a ↔ ∃ A bs, (A, a, bs) ∈ G.rules ∧ y = encodeGNFRule G A bs := by
  simp only [altsForTerm, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨A, a', bs⟩, ⟨hr, rfl⟩, rfl⟩
    exact ⟨A, bs, hr, rfl⟩
  · rintro ⟨A, bs, hr, rfl⟩
    exact ⟨(A, a, bs), ⟨hr, rfl⟩, rfl⟩

/-- Greibach's GNF-to-homomorphism compiler: maps each terminal `a` to the `d`-terminated
    choice block `encodeChoices (altsForTerm G a) ++ [delimD]`. -/
def compileGNFToHom {k : Nat} {T : Type} [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (a : T) : List G73Sym :=
  encodeChoices (altsForTerm G a) ++ [.delimD]

/-- Every letter image under `compileGNFToHom G` is nonempty. -/
theorem compileGNFToHom_ne_nil {k : Nat} {T : Type} [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (a : T) : compileGNFToHom G a ≠ [] := by
  simp [compileGNFToHom]

/-- `homWord (compileGNFToHom G) w = []` iff `w = []`. -/
theorem homWord_compileGNFToHom_eq_nil_iff {k : Nat} {T : Type} [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (w : List T) :
    homWord (compileGNFToHom G) w = [] ↔ w = [] := by
  cases w with
  | nil => simp
  | cons a rest =>
    simp only [homWord_cons, List.append_eq_nil_iff, List.cons_ne_nil, iff_false, not_and]
    intro h
    exact (compileGNFToHom_ne_nil G a h).elim

/-- Unique `d`-block splitting: two lists of `d`-free blocks produce the same `d`-delimited
    flattening iff the block lists are equal. -/
theorem delimD_blocks_injective {bs1 bs2 : List (List G73Sym)}
    (h1 : ∀ u ∈ bs1, NoDelimD u) (h2 : ∀ u ∈ bs2, NoDelimD u)
    (heq : bs1.flatMap (fun u => u ++ [.delimD]) = bs2.flatMap (fun u => u ++ [.delimD])) :
    bs1 = bs2 := by
  induction bs1 generalizing bs2 with
  | nil =>
    cases bs2 with
    | nil => rfl
    | cons u2 rest2 =>
      simp only [List.flatMap_nil, List.flatMap_cons] at heq
      have hlen := congrArg List.length heq
      simp at hlen
  | cons u1 rest1 ih =>
    cases bs2 with
    | nil =>
      simp only [List.flatMap_nil, List.flatMap_cons] at heq
      have hlen := congrArg List.length heq
      simp at hlen
    | cons u2 rest2 =>
      simp only [List.flatMap_cons, List.append_assoc] at heq
      have hu1 : NoDelimD u1 := h1 u1 (List.mem_cons_self ..)
      have hu2 : NoDelimD u2 := h2 u2 (List.mem_cons_self ..)
      have hequ : u1 = u2 := by
        rcases List.append_eq_append_iff.mp heq with ⟨t, rfl, ht⟩ | ⟨t, rfl, ht⟩
        · cases t with
          | nil => simp
          | cons c _ =>
            have hc : c = .delimD := by
              have := congrArg List.head? ht
              simpa using this.symm
            subst hc
            exact absurd rfl (hu2 .delimD (by simp))
        · cases t with
          | nil => simp
          | cons c _ =>
            have hc : c = .delimD := by
              have := congrArg List.head? ht
              simpa using this.symm
            subst hc
            exact absurd rfl (hu1 .delimD (by simp))
      subst hequ
      have hrest : rest1.flatMap (fun u => u ++ [.delimD]) =
          rest2.flatMap (fun u => u ++ [.delimD]) := by
        have h' := List.append_cancel_left heq
        simpa using h'
      exact congrArg (u1 :: ·)
        (ih (fun u hu => h1 u (List.mem_cons_of_mem _ hu))
            (fun u hu => h2 u (List.mem_cons_of_mem _ hu)) hrest)

/-- Stack-based leftmost GNF derivation relation (one terminal consumed per step). -/
inductive GNFLeftDerives {k : Nat} {T : Type} (G : GNFGrammar (Fin k) T) :
    List (Fin k) → List T → Prop where
  -- Empty stack derives empty word.
  | nil : GNFLeftDerives G [] []
  -- Expand the top nonterminal `A` by `(A, a, bs)` and continue on `bs ++ rest`.
  | step {A : Fin k} {a : T} {bs rest : List (Fin k)} {w : List T} :
      (A, a, bs) ∈ G.rules → GNFLeftDerives G (bs ++ rest) w →
      GNFLeftDerives G (A :: rest) (a :: w)

/-- Concatenation for `GNFLeftDerives`. -/
theorem gnfLeftDerives_append {k : Nat} {T : Type} {G : GNFGrammar (Fin k) T}
    {α β : List (Fin k)} {u v : List T}
    (h1 : GNFLeftDerives G α u) (h2 : GNFLeftDerives G β v) :
    GNFLeftDerives G (α ++ β) (u ++ v) := by
  induction h1 with
  | nil => simpa using h2
  | step hr _ ih =>
    exact GNFLeftDerives.step hr (by simpa [List.append_assoc] using ih)

/-- `GNFLeftDerives G α w` is equivalent to parse-forest derivation `GNFDerivesSeq G α w`. -/
theorem gnfLeftDerives_iff_derivesSeq {k : Nat} {T : Type} {G : GNFGrammar (Fin k) T}
    {α : List (Fin k)} {w : List T} :
    GNFLeftDerives G α w ↔ GNFDerivesSeq G α w := by
  constructor
  · intro h
    induction h with
    | nil => exact GNFDerivesSeq.nil
    | @step A a bs rest w' hr _ ih =>
      -- Split `GNFDerivesSeq G (bs ++ rest) w'` into `bs` and `rest`
      have hsplit : ∀ (α1 α2 : List (Fin k)) (w : List T),
          GNFDerivesSeq G (α1 ++ α2) w →
          ∃ u v, w = u ++ v ∧ GNFDerivesSeq G α1 u ∧ GNFDerivesSeq G α2 v := by
        intro α1
        induction α1 with
        | nil => intro _ _ hs; exact ⟨[], _, rfl, GNFDerivesSeq.nil, hs⟩
        | cons X xs ihx =>
          intro α2 w hs
          cases hs with
          | cons hrx h1 h2 =>
            obtain ⟨u2, v2, rfl, hu2, hv2⟩ := ihx α2 _ h2
            exact ⟨_ :: (_ ++ u2), v2, by simp [List.append_assoc],
              GNFDerivesSeq.cons hrx h1 hu2, hv2⟩
      obtain ⟨u, v, rfl, hu, hv⟩ := hsplit bs rest w' ih
      exact GNFDerivesSeq.cons hr hu hv
  · intro h
    induction h with
    | nil => exact GNFLeftDerives.nil
    | cons hr _ _ ih1 ih2 =>
      exact GNFLeftDerives.step hr (gnfLeftDerives_append ih1 ih2)

/-- Core stack simulation: `GNFLeftDerives G α w` holds iff there exist valid rule choices
    `y₁, …, yₙ` for `w₁, …, wₙ` whose concatenation drives `dyck2Run` from
    `encodeGNFStack G α` to the empty stack `[]`. -/
theorem gnfLeftDerives_iff_dyck2_choices {k : Nat} {T : Type} [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (α : List (Fin k)) (w : List T) :
    GNFLeftDerives G α w ↔
      ∃ (ys : List (List Dyck2Sym)) (hlen : ys.length = w.length),
        (∀ (i : Nat) (hi : i < w.length), ys[i]'(hlen.symm ▸ hi) ∈ altsForTerm G (w[i]'hi)) ∧
        dyck2Run (encodeGNFStack G α) ys.flatten = some [] := by
  induction w generalizing α with
  | nil =>
    constructor
    · intro h
      cases h
      exact ⟨[], rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim, rfl⟩
    · rintro ⟨ys, hlen, _, hrun⟩
      cases ys with
      | cons _ _ => simp at hlen
      | nil =>
        cases α with
        | nil => exact GNFLeftDerives.nil
        | cons A rest =>
          simp [dyck2Run, encodeGNFStack, stackFrame] at hrun
  | cons a rest ih =>
    constructor
    · intro h
      cases h with
      | @step A _ bs restNT _ hr htail =>
        obtain ⟨ys', hlen', hmem', hrun'⟩ := (ih (bs ++ restNT)).mp htail
        refine ⟨encodeGNFRule G A bs :: ys', by simp [hlen'], ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => exact (mem_altsForTerm_iff G a _).mpr ⟨A, bs, hr, rfl⟩
          | succ j => exact hmem' j (Nat.lt_of_succ_lt_succ hi)
        · simp only [List.flatten_cons, dyck2Run_append, dyck2Run_encodeGNFRule_eq,
            Option.bind_some]
          exact hrun'
    · rintro ⟨ys, hlen, hmem, hrun⟩
      cases ys with
      | nil => simp at hlen
      | cons y0 ys' =>
        have hy0 : y0 ∈ altsForTerm G a := hmem 0 (Nat.zero_lt_succ _)
        obtain ⟨A, bs, hr, rfl⟩ := (mem_altsForTerm_iff G a y0).mp hy0
        simp only [List.flatten_cons, dyck2Run_append] at hrun
        cases α with
        | nil =>
          simp [encodeGNFStack, dyck2Run_encodeGNFRule_nil] at hrun
        | cons C restNT =>
          by_cases hAC : A = C
          · subst hAC
            rw [dyck2Run_encodeGNFRule_eq, Option.bind_some] at hrun
            have htail : GNFLeftDerives G (bs ++ restNT) rest :=
              (ih (bs ++ restNT)).mpr ⟨ys', by simpa using hlen,
                fun j hj => hmem (j + 1) (Nat.succ_lt_succ hj), hrun⟩
            exact GNFLeftDerives.step hr htail
          · rw [dyck2Run_encodeGNFRule_ne G hAC] at hrun
            simp at hrun

/-- **Bidirectional Simulation (`greib73_mem_gnf_iff_hom_mem_hardestCFL`):**
    For every strict GNF grammar `G` and every word `w`, `w` is accepted by `G` iff its
    homomorphic image under `compileGNFToHom G` belongs to Greibach's hardest CFL `L₀`. -/
theorem greib73_mem_gnf_iff_hom_mem_hardestCFL {k : Nat} {T : Type} [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (w : List T) :
    G.accepts w ↔ hardestCFL (homWord (compileGNFToHom G) w) := by
  have hstart : encodeGNFStack G [G.start] = [.brack] := by
    simp [encodeGNFStack, stackFrame]
  have hhom : homWord (compileGNFToHom G) w =
      (w.map fun a => encodeChoices (altsForTerm G a)).flatMap (fun u => u ++ [.delimD]) := by
    induction w with
    | nil => rfl
    | cons a rest ih => simp [homWord_cons, compileGNFToHom, ih]
  constructor
  · intro hacc
    have hne : w ≠ [] := gnfGrammar_nonempty hacc
    have hleft : GNFLeftDerives G [G.start] w := gnfLeftDerives_iff_derivesSeq.mpr hacc
    obtain ⟨ys, hlen, hmem, hrun⟩ := (gnfLeftDerives_iff_dyck2_choices G [G.start] w).mp hleft
    refine ⟨w.map (fun a => encodeChoices (altsForTerm G a)), ys,
      by simp [hlen], by simp [hne], ?_, hhom, ?_⟩
    · intro i hi
      have hiw : i < w.length := by simpa using hi
      have hget : (w.map (fun a => encodeChoices (altsForTerm G a)))[i]'hi =
          encodeChoices (altsForTerm G (w[i]'hiw)) := by simp
      rw [hget]
      exact (isChoiceBlock_encodeChoices_iff _ _).mpr (hmem i hiw)
    · rw [dyck2_iff_stack_balanced]
      simp only [dyck2Run, dyck2Step]
      rwa [hstart] at hrun
  · rintro ⟨blocks, ys, hlen, hne, hcb, hw, hdyck⟩
    rw [hhom] at hw
    have hno1 : ∀ u ∈ w.map (fun a => encodeChoices (altsForTerm G a)), NoDelimD u := by
      intro u hu
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
      exact noDelimD_encodeChoices _
    have hno2 : ∀ u ∈ blocks, NoDelimD u := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      exact noDelimD_of_isChoiceBlock (hcb i hi)
    have hbeq : w.map (fun a => encodeChoices (altsForTerm G a)) = blocks :=
      delimD_blocks_injective hno1 hno2 hw
    have hlenw : ys.length = w.length := by
      have := congrArg List.length hbeq
      simp only [List.length_map] at this
      omega
    have hmem : ∀ (i : Nat) (hi : i < w.length),
        ys[i]'(hlenw.symm ▸ hi) ∈ altsForTerm G (w[i]'hi) := by
      intro i hi
      have hi' : i < blocks.length := by
        have := congrArg List.length hbeq
        simp only [List.length_map] at this
        omega
      have hcb_i := hcb i hi'
      have hget : blocks[i]'hi' = encodeChoices (altsForTerm G (w[i]'hi)) := by
        have := congrArg (fun l => l[i]?) hbeq
        simp [hi, hi'] at this
        exact this.symm
      rw [hget] at hcb_i
      exact (isChoiceBlock_encodeChoices_iff _ _).mp hcb_i
    have hrun : dyck2Run (encodeGNFStack G [G.start]) ys.flatten = some [] := by
      rw [hstart]
      have hd := (dyck2_iff_stack_balanced _).mp hdyck
      simpa [dyck2Run, dyck2Step] using hd
    have hleft : GNFLeftDerives G [G.start] w :=
      (gnfLeftDerives_iff_dyck2_choices G [G.start] w).mpr ⟨ys, hlenw, hmem, hrun⟩
    exact gnfLeftDerives_iff_derivesSeq.mp hleft

/-- Binary-alphabet bidirectional simulation: `G.accepts w` iff the composed binary homomorphism
    `compHom binEncodeSym (compileGNFToHom G)` maps `w` into `hardestCFLBin`. -/
theorem greib73_mem_gnf_iff_hom_mem_hardestCFLBin {k : Nat} {T : Type} [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (w : List T) :
    G.accepts w ↔ hardestCFLBin (homWord (compHom binEncodeSym (compileGNFToHom G)) w) := by
  rw [homWord_comp]
  exact (greib73_mem_gnf_iff_hom_mem_hardestCFL G w).trans (hardestCFL_iff_binEncodeWord _)

/-- Prepending `lParen` padding before `encodeChoices alts` preserves choice-block membership. -/
theorem isChoiceBlock_pad_encodeChoices_iff (pad : Nat) (alts : List (List Dyck2Sym))
    (y : List Dyck2Sym) :
    IsChoiceBlock (List.replicate pad .lParen ++ encodeChoices alts) y ↔ y ∈ alts := by
  constructor
  · rintro ⟨x, z, hx, hz, heq⟩
    have hpref : ∃ x', x = List.replicate pad .lParen ++ x' := by
      have h1 : List.replicate pad .lParen ++ encodeChoices alts =
          x ++ (.sepC :: (y.map Dyck2Sym.toG73 ++ [.sepC] ++ z)) := by
        simpa [List.append_assoc] using heq
      rcases List.append_eq_append_iff.mp h1 with ⟨t, ht1, _⟩ | ⟨t, ht1, ht2⟩
      · exact ⟨t, ht1⟩
      · cases t with
        | nil => exact ⟨[], by simpa using ht1.symm⟩
        | cons c _ =>
          have hmem : c ∈ List.replicate pad G73Sym.lParen := by rw [ht1]; simp
          have hc1 : c = .lParen := List.eq_of_mem_replicate hmem
          have hc2 : c = .sepC := by
            have := congrArg List.head? ht2
            simpa using this.symm
          rw [hc1] at hc2
          cases hc2
    rcases hpref with ⟨x', rfl⟩
    have htail : encodeChoices alts =
        x' ++ [.sepC] ++ y.map Dyck2Sym.toG73 ++ [.sepC] ++ z := by
      have h1 : List.replicate pad .lParen ++ encodeChoices alts =
          List.replicate pad .lParen ++ (x' ++ [.sepC] ++ y.map Dyck2Sym.toG73 ++ [.sepC] ++ z) := by
        simpa [List.append_assoc] using heq
      exact List.append_cancel_left h1
    exact (choice_mem_encodeChoices_iff alts y).mp ⟨x', z, htail⟩
  · intro hy
    obtain ⟨x, z, hx, hz, heq⟩ := (isChoiceBlock_encodeChoices_iff alts y).mpr hy
    refine ⟨List.replicate pad .lParen ++ x, z, ?_, hz, by simp [heq, List.append_assoc]⟩
    intro s hs
    rcases List.mem_append.mp hs with hrep | hx'
    · rw [List.eq_of_mem_replicate hrep]; decide
    · exact hx s hx'

/-- Fixed-width padded version of `compileGNFToHom G` over a finite alphabet `[Fintype T]`:
    every letter image has exact uniform length `homScale (compileGNFToHom G) ≥ 1`. -/
def compileGNFToFixedHom {k : Nat} {T : Type} [Fintype T] [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (a : T) : List G73Sym :=
  let pad := homScale (compileGNFToHom G) - (compileGNFToHom G a).length
  List.replicate pad .lParen ++ compileGNFToHom G a

/-- Every letter image under `compileGNFToFixedHom G` has exact length
    `homScale (compileGNFToHom G)`. -/
theorem compileGNFToFixedHom_length {k : Nat} {T : Type} [Fintype T] [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (a : T) :
    (compileGNFToFixedHom G a).length = homScale (compileGNFToHom G) := by
  have hle : (compileGNFToHom G a).length ≤ homScale (compileGNFToHom G) :=
    (length_le_homMaxLen (compileGNFToHom G) a).trans (Nat.le_max_right 1 _)
  simp only [compileGNFToFixedHom, List.length_append, List.length_replicate]
  omega

/-- Bidirectional simulation for the fixed-width padded compiler `compileGNFToFixedHom G`. -/
theorem greib73_mem_gnf_iff_fixedHom_mem_hardestCFL {k : Nat} {T : Type} [Fintype T] [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (w : List T) :
    G.accepts w ↔ hardestCFL (homWord (compileGNFToFixedHom G) w) := by
  let padOf : T → Nat := fun a => homScale (compileGNFToHom G) - (compileGNFToHom G a).length
  let blkOf : T → List G73Sym := fun a =>
    List.replicate (padOf a) .lParen ++ encodeChoices (altsForTerm G a)
  have hno : ∀ a : T, NoDelimD (blkOf a) := fun a s hs => by
    rcases List.mem_append.mp hs with hrep | hch
    · rw [List.eq_of_mem_replicate hrep]; decide
    · exact noDelimD_encodeChoices _ s hch
  have hhom : homWord (compileGNFToFixedHom G) w =
      (w.map blkOf).flatMap (fun u => u ++ [.delimD]) := by
    induction w with
    | nil => rfl
    | cons a rest ih =>
      simp [homWord_cons, compileGNFToFixedHom, compileGNFToHom, blkOf, padOf,
        List.append_assoc, ih]
  have hstart : encodeGNFStack G [G.start] = [.brack] := by
    simp [encodeGNFStack, stackFrame]
  constructor
  · intro hacc
    have hne : w ≠ [] := gnfGrammar_nonempty hacc
    have hleft : GNFLeftDerives G [G.start] w := gnfLeftDerives_iff_derivesSeq.mpr hacc
    obtain ⟨ys, hlen, hmem, hrun⟩ := (gnfLeftDerives_iff_dyck2_choices G [G.start] w).mp hleft
    refine ⟨w.map blkOf, ys, by simp [hlen], by simp [hne], ?_, hhom, ?_⟩
    · intro i hi
      have hiw : i < w.length := by simpa using hi
      have hget : (w.map blkOf)[i]'hi = blkOf (w[i]'hiw) := by simp
      rw [hget]
      exact (isChoiceBlock_pad_encodeChoices_iff _ _ _).mpr (hmem i hiw)
    · rw [dyck2_iff_stack_balanced]
      simp only [dyck2Run, dyck2Step]
      rwa [hstart] at hrun
  · rintro ⟨blocks, ys, hlen, _, hcb, hw, hdyck⟩
    rw [hhom] at hw
    have hno1 : ∀ u ∈ w.map blkOf, NoDelimD u := by
      intro u hu
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hu
      exact hno a
    have hno2 : ∀ u ∈ blocks, NoDelimD u := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hu
      exact noDelimD_of_isChoiceBlock (hcb i hi)
    have hbeq : w.map blkOf = blocks := delimD_blocks_injective hno1 hno2 hw
    have hlenw : ys.length = w.length := by
      have := congrArg List.length hbeq
      simp only [List.length_map] at this
      omega
    have hmem : ∀ (i : Nat) (hi : i < w.length),
        ys[i]'(hlenw.symm ▸ hi) ∈ altsForTerm G (w[i]'hi) := by
      intro i hi
      have hi' : i < blocks.length := by
        have := congrArg List.length hbeq
        simp only [List.length_map] at this
        omega
      have hcb_i := hcb i hi'
      have hget : blocks[i]'hi' = blkOf (w[i]'hi) := by
        have := congrArg (fun l => l[i]?) hbeq
        simp [hi, hi'] at this
        exact this.symm
      rw [hget] at hcb_i
      exact (isChoiceBlock_pad_encodeChoices_iff _ _ _).mp hcb_i
    have hrun : dyck2Run (encodeGNFStack G [G.start]) ys.flatten = some [] := by
      rw [hstart]
      have hd := (dyck2_iff_stack_balanced _).mp hdyck
      simpa [dyck2Run, dyck2Step] using hd
    exact gnfLeftDerives_iff_derivesSeq.mp
      ((gnfLeftDerives_iff_dyck2_choices G [G.start] w).mpr ⟨ys, hlenw, hmem, hrun⟩)

/-- Fixed-width binary homomorphism compiler `T → List Bool`, mapping every symbol to a binary
    block of exact length `3 * homScale (compileGNFToHom G)`. -/
def compileGNFToFixedBinHom {k : Nat} {T : Type} [Fintype T] [DecidableEq T]
    (G : GNFGrammar (Fin k) T) : T → List Bool :=
  compHom binEncodeSym (compileGNFToFixedHom G)

/-- Every letter image under `compileGNFToFixedBinHom G` has exact constant length
    `3 * homScale (compileGNFToHom G)`. -/
theorem compileGNFToFixedBinHom_length {k : Nat} {T : Type} [Fintype T] [DecidableEq T]
    (G : GNFGrammar (Fin k) T) (a : T) :
    (compileGNFToFixedBinHom G a).length = 3 * homScale (compileGNFToHom G) := by
  change (binEncodeWord (compileGNFToFixedHom G a)).length = _
  rw [binEncodeWord_length, compileGNFToFixedHom_length]

/-- Bidirectional simulation for the fixed-width binary compiler `compileGNFToFixedBinHom G`. -/
theorem greib73_mem_gnf_iff_fixedBinHom_mem_hardestCFLBin {k : Nat} {T : Type} [Fintype T]
    [DecidableEq T] (G : GNFGrammar (Fin k) T) (w : List T) :
    G.accepts w ↔ hardestCFLBin (homWord (compileGNFToFixedBinHom G) w) := by
  rw [compileGNFToFixedBinHom, homWord_comp]
  exact (greib73_mem_gnf_iff_fixedHom_mem_hardestCFL G w).trans (hardestCFL_iff_binEncodeWord _)

end PNP.Greib73HardestCFLConstructionCore
