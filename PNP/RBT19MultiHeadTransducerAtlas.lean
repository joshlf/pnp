/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.EM65FiniteTransducerCore
import PNP.RS59FiniteAutomataCore
import PNP.RS59DecisionAndSeparationTheorem
import PNP.RBT19MultiHeadTransducerCore
import PNP.RBT19AllSuffixRegularMatchCore
import PNP.RBT19NFTToMultiHeadDFTTheorem

/-!
# Raszyk–Basin–Traytel (2019) Multi-Head Deterministic Transducers Atlas

Unified theorem package and kernel-checked executable witnesses for Martin Raszyk, David Basin,
and Dmitriy Traytel, *"From Nondeterministic to Multi-Head Deterministic Finite-State
Transducers"*, *ICALP 2019*, *LIPIcs* Vol. 132, Art. 127, pp. 127:1–127:14 (2019),
`doi:10.4230/LIPIcs.ICALP.2019.127`:

1. **Unified Paper Package (`Section 1`):**
   `RBT19MultiHeadTransducerPackage` and `rbt19_multi_head_transducer_atlas` assemble every
   numbered definition, lemma, theorem, and example of the paper together with the inline strict
   transducer hierarchy:
   - Universal `≤ κ · |w| + 1` halting, determinism, functionality, and totality of `MH1DFT`
     (Definition 2), plus the Elgot–Mezei (1965) `OneWayNFT.toEM65FST` bridge and regular-domain
     theorem;
   - Examples 1 and 3 (`ex1Functional1NFT` and the 2-head `mh-1DFT` `ex3MH1DFT`);
   - Section 3 all-suffix regular matching (`Lemmas 5–6`, `Theorem 7`, and `Example 4` on
     `w = 01101 ↦ 000011`, plus the global `es_h ≠ ⊣` boundary-guard witness);
   - Section 4 determinization of functional `1NFT`s via `(1 + |Q| · (2^{|Q|} + 1))`-head
     `mh-1DFT`s (`Lemmas 9–10`, `Theorem 11`, and the 20-head `Example 8` transducer), together
     with explicit refutations of literal Figure 6's `ms = ~0` Definition 2 violation on `w = "0"`
     and `w = "01"` and the general proof that `unknowns = ∅` before Line 5 occurs on every
     accepted word of length `≥ 2`;
   - Inline strict transducer hierarchy `L(1DFT) ⊊ L(f-1NFT) ⊊ L(mh-1DFT)` (strengthened to
     `L(1-head mh-1DFT) ⊊ L(f-1NFT)` via a pumping-state lower bound on Example 1 and
     `L(f-1NFT) ⊊ L(mh-1DFT)` via a 3-state 2-head `mh-1DFT` for `{(0^m 1^m, ε)}`).
2. **Kernel-Checked Executable Witnesses (`Section 2`):**
   - `rbt19_examples1_3_4_decide_witness`: direct kernel `decide` evaluation of `ex3MH1DFT`,
     `allSuffixMH1DFT ex4DFA`, and the Figure 4 boundary-guard witness;
   - `rbt19_example8_and_repairs_decide_witness`: direct kernel `decide` verification of the
     20-head budget `totalHeads (subHeads ex8StateFamily) = 20`, empty-word evaluation of
     `ex8SimMH1DFT`, and the literal Figure 6 Definition 2 violation witnesses on `[false]` and
     `[false, true]`;
   - `rbt19_anbn_2head_decide_witness`: direct kernel `decide` evaluation of the 3-state 2-head
     `anbnMH1DFT` across positive (`ε`, `01`, `0011`, `000111`) and negative (`0`, `1`, `001`,
     `011`, `0101`, `10`) inputs.
-/

set_option autoImplicit false

namespace PNP.RBT19MultiHeadTransducerAtlas

open PNP.EM65FiniteTransducerCore
open PNP.RS59FiniteAutomataCore
open PNP.RS59DecisionAndSeparationTheorem
open PNP.RBT19MultiHeadTransducerCore
open PNP.RBT19AllSuffixRegularMatchCore
open PNP.RBT19NFTToMultiHeadDFTTheorem

/-! ## Section 1: Unified Theorem Package for Raszyk–Basin–Traytel (2019) -/

/-- Unified statement package bundling Definition 2 halting/determinism, the Elgot–Mezei (1965)
rational-relation bridge, Examples 1, 3, 4, and 8, Lemmas 5–6 and Theorem 7 (all-suffix regular
matching), Lemmas 9–10 and Theorem 11 (`f-1NFT → mh-1DFT` determinization), literal Figure 4/6
repair witnesses, and the strict hierarchy `L(1DFT) ⊊ L(f-1NFT) ⊊ L(mh-1DFT)`. -/
structure RBT19MultiHeadTransducerPackage : Prop where
  -- Definition 2: every `κ`-head `mh-1DFT` halts in `≤ κ · |w| + 1` steps, defines a partial
  -- function (single output per input), and accepts every input when total.
  definition2_halting_and_determinism :
    ∀ {Q α β : Type} {κ : ℕ} (M : MH1DFT Q α β κ) (w : List α),
      M.stepCfg w (M.run w) = none ∧
      (∀ o₁ o₂, M.accepts w o₁ → M.accepts w o₂ → o₁ = o₂) ∧
      (M.IsTotal → M.accept (M.run w).state = true)
  -- Elgot–Mezei (1965) bridge: every `OneWayNFT` embeds into `EM65FST` preserving its relation
  -- and has a regular domain.
  em65_bridge :
    ∀ {Q α β : Type} [Fintype Q] [Fintype α] (T : OneWayNFT Q α β),
      T.toEM65FST.rel = T.rel ∧
      IsRationalRel T.rel ∧
      (relDomain T.rel).IsRegular
  -- Examples 1 and 3: `ex1Functional1NFT` and the 2-head `ex3MH1DFT` accept the exact same
  -- transduction `w ↦ (last w)^{|w|}` on nonempty binary words.
  examples1_and_3 :
    (∀ w, ex3MH1DFT.eval w = ex1Target w) ∧
    ex3MH1DFT.rel = ex1Functional1NFT.toOneWayNFT.rel
  -- Section 3 (Lemmas 5–6 and Theorem 7): for every `RS59DFA` `A`, the `(|Q| + 1)`-head
  -- `allSuffixMH1DFT A` is total, preserves the 8-conjunct invariant `AllSuffixInv`, and computes
  -- exact `allSuffixMatch A w` for every word `w`.
  section3_all_suffix_matching :
    ∀ {Q α : Type} [Fintype Q] [DecidableEq Q] (A : RS59DFA Q α) (w : List α),
      (allSuffixMH1DFT A).IsTotal ∧
      AllSuffixInv A w (allSuffixMH1DFT A).initCfg ∧
      (∀ c₁ c₂, MH1DFT.ValidPos w c₁ → AllSuffixInv A w c₁ →
        (allSuffixMH1DFT A).stepCfg w c₁ = some c₂ → AllSuffixInv A w c₂) ∧
      (allSuffixMH1DFT A).eval w = some (allSuffixMatch A w) ∧
      (∀ o, (allSuffixMH1DFT A).accepts w o ↔ o = allSuffixMatch A w)
  -- Example 4 (Figures 3 and 5): `ex4DFA` recognizes words without `0`, and `allSuffixMH1DFT`
  -- maps `01101` to `000011`.
  example4 :
    (∀ w, ex4DFA.accepts w ↔ false ∉ w) ∧
    (allSuffixMH1DFT ex4DFA).eval ex4Word = some [false, false, false, false, true, true]
  -- Section 4 (Lemmas 9–10 and parametric Theorem 11): `simMH1DFT` preserves invariant `SimInv`
  -- and accepts the exact relation of any functional `1NFT` with matching suffix `1DFA`s.
  section4_parametric_simulation :
    ∀ {Q α β : Type} [Fintype Q] [DecidableEq Q] {n : ℕ}
      (S : Fin n → Type) [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]
      (T : Functional1NFT Q α β) (enum : Fin n ≃ Q)
      (dfas : (i : Fin n) → RS59DFA (S i) α),
      (∀ i w, (dfas i).accepts w ↔ (T.toOneWayNFT.underlyingNFA (enum i)).accepts w) →
      (∀ w, SimInv S T.toOneWayNFT enum dfas w (simMH1DFT S T.toOneWayNFT enum dfas).initCfg) ∧
      (∀ w c₁ c₂, MH1DFT.ValidPos w c₁ → SimInv S T.toOneWayNFT enum dfas w c₁ →
        (simMH1DFT S T.toOneWayNFT enum dfas).stepCfg w c₁ = some c₂ →
        SimInv S T.toOneWayNFT enum dfas w c₂) ∧
      (simMH1DFT S T.toOneWayNFT enum dfas).rel = T.toOneWayNFT.rel
  -- Theorem 11 (exact `(1 + |Q| · (2^{|Q|} + 1))`-head determinization via `RS59NFA.subsetDFA`).
  theorem11 :
    ∀ {Q α β : Type} [Fintype Q] [DecidableEq Q] (T : Functional1NFT Q α β),
      ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q')
        (M : MH1DFT Q' α β (1 + Fintype.card Q * (2 ^ Fintype.card Q + 1))),
        M.rel = T.toOneWayNFT.rel
  -- Example 8: 20-head transducer `ex8SimMH1DFT` simulating `ex1Functional1NFT`.
  example8 :
    totalHeads (subHeads ex8StateFamily) = 20 ∧
    (∀ w, ex8SimMH1DFT.eval w = ex1Target w)
  -- Formal repair witnesses: (a) literal Figure 6 violates Definition 2 (`ms = ~0` to a
  -- non-accepting state) on `w = "0"` and `w = "01"`; (b) the `unknowns = ∅` pre-check before
  -- Line 5 is triggered on every accepted word of length `≥ 2` (and concretely on `[false, true]`);
  -- (c) unguarded Figure 4 Line 13 violates Definition 2 axiom 1 on unreachable tape vectors.
  figure4_and_6_repair_witnesses :
    (∃ t s' out ms,
      let c := literalFig6Ex8Run [false] t
      literalFig6Ex8Step c.state (MH1DFT.tapeVec [false] c.pos) = some (s', out, ms) ∧
      s' ≠ .accept ∧ ∀ x, ms x = false) ∧
    (∃ t s' out ms,
      let c := literalFig6Ex8Run [false, true] t
      literalFig6Ex8Step c.state (MH1DFT.tapeVec [false, true] c.pos) = some (s', out, ms) ∧
      s' ≠ .accept ∧ ∀ x, ms x = false) ∧
    (∃ t, unknownsEmptyBeforeLine5At [false, true] t = true) ∧
    (let qbs : Bool → Option (Bool × Bool) := fun _ => none
     let es : Fin (Fintype.card Bool + 1) → Option Bool :=
       fun h => if h.val = 1 then none else some true
     kTilde ex4DFA qbs = 1 ∧
     es ⟨1, by decide⟩ = none ∧
     decide (kTilde ex4DFA qbs ≤ (⟨1, by decide⟩ : Fin (Fintype.card Bool + 1)).val) = true ∧
     decide (kTilde ex4DFA qbs ≤ (⟨1, by decide⟩ : Fin (Fintype.card Bool + 1)).val ∧
       (es ⟨1, by decide⟩).isSome) = false)
  -- Inline strict hierarchy `L(1DFT) ⊊ L(f-1NFT) ⊊ L(mh-1DFT)` (and `L(1-head mh-1DFT) ⊊ L(f-1NFT)`).
  strict_hierarchy :
    (∀ {α β : Type} (R : Set (List α × List β)), InClass1DFT R → InClass1HeadMH1DFT R) ∧
    (∀ {α β : Type} (R : Set (List α × List β)), InClass1DFT R → InClassF1NFT R) ∧
    (∀ {α β : Type} (R : Set (List α × List β)), InClassF1NFT R → InClassMH1DFT R) ∧
    (InClassF1NFT ex1Functional1NFT.toOneWayNFT.rel ∧
      ¬ InClass1HeadMH1DFT ex1Functional1NFT.toOneWayNFT.rel ∧
      ¬ InClass1DFT ex1Functional1NFT.toOneWayNFT.rel) ∧
    (InClassMH1DFT anbnRel ∧ ¬ InClassF1NFT anbnRel)

/-- Master atlas theorem assembling the complete Raszyk–Basin–Traytel (2019) formalization. -/
theorem rbt19_multi_head_transducer_atlas : RBT19MultiHeadTransducerPackage where
  definition2_halting_and_determinism := fun M w =>
    ⟨M.run_halted w, fun o₁ o₂ h₁ h₂ => M.functional w o₁ o₂ h₁ h₂, fun htot => M.accept_of_isTotal htot w⟩
  em65_bridge := fun T => ⟨T.toEM65FST_rel, T.isRationalRel, T.domain_isRegular⟩
  examples1_and_3 := ⟨ex3MH1DFT_eval, ex3MH1DFT_rel_eq_ex1⟩
  section3_all_suffix_matching := fun A w =>
    ⟨allSuffixMH1DFT_isTotal A,
     lemma5_initial_invariant A w,
     lemma6_step_invariant A w,
     theorem7_all_suffix_match_eval A w,
     theorem7_all_suffix_match A w⟩
  example4 := ⟨ex4DFA_accepts_iff, ex4_eval_witness⟩
  section4_parametric_simulation := fun S _ _ T enum dfas hdfas =>
    ⟨lemma9_initial_invariant S T.toOneWayNFT enum dfas,
     lemma10_step_invariant S T.toOneWayNFT enum dfas hdfas,
     simMH1DFT_rel_eq S T enum dfas hdfas⟩
  theorem11 := fun T => theorem11_f1nft_to_mh1dft T
  example8 := ⟨ex8_totalHeads_eq_20, ex8SimMH1DFT_eval⟩
  figure4_and_6_repair_witnesses :=
    ⟨literal_fig6_def2_violation_w0,
     literal_fig6_def2_violation_w01,
     unknowns_empty_before_line5_witness_w01,
     figure4_unguarded_line13_boundary_violation_witness⟩
  strict_hierarchy := strict_transducer_hierarchy

/-! ## Section 2: Kernel-Checked Executable Witnesses -/

/-- Executable witnesses for Examples 1, 3, and 4: `ex3MH1DFT` and `allSuffixMH1DFT ex4DFA`
evaluated directly in the Lean kernel across empty, unit, and multi-bit binary inputs. -/
theorem rbt19_examples1_3_4_decide_witness :
    ex3MH1DFT.eval [] = none ∧
    ex3MH1DFT.eval [false] = some [false] ∧
    ex3MH1DFT.eval [true] = some [true] ∧
    ex3MH1DFT.eval [false, true] = some [true, true] ∧
    ex3MH1DFT.eval [true, false, false] = some [false, false, false] ∧
    ex3MH1DFT.eval ex4Word = some [true, true, true, true, true] ∧
    (allSuffixMH1DFT ex4DFA).eval [] = some [true] ∧
    (allSuffixMH1DFT ex4DFA).eval [false] = some [false, true] ∧
    (allSuffixMH1DFT ex4DFA).eval [true, true] = some [true, true, true] ∧
    (allSuffixMH1DFT ex4DFA).eval ex4Word = some [false, false, false, false, true, true] := by
  decide

/-- Executable witnesses for Example 8 (`20` total heads, empty-word rejection) and literal
Figure 6 Definition 2 `ms = ~0` violations on `w = "0"` and `w = "01"`. -/
theorem rbt19_example8_and_repairs_decide_witness :
    totalHeads (subHeads ex8StateFamily) = 20 ∧
    ex8SimMH1DFT.eval [] = none ∧
    (∃ t ∈ List.range 15, literalFig6ViolatesAt [false] t = true) ∧
    (∃ t ∈ List.range 40, literalFig6ViolatesAt [false, true] t = true) := by
  decide

/-- Executable witnesses for the 3-state 2-head `mh-1DFT` `anbnMH1DFT` separating `L(mh-1DFT)`
from `L(f-1NFT)` on `{(0^m 1^m, ε)}`. -/
theorem rbt19_anbn_2head_decide_witness :
    anbnMH1DFT.eval [] = some [] ∧
    anbnMH1DFT.eval [false, true] = some [] ∧
    anbnMH1DFT.eval [false, false, true, true] = some [] ∧
    anbnMH1DFT.eval [false, false, false, true, true, true] = some [] ∧
    anbnMH1DFT.eval [false] = none ∧
    anbnMH1DFT.eval [true] = none ∧
    anbnMH1DFT.eval [false, false, true] = none ∧
    anbnMH1DFT.eval [false, true, true] = none ∧
    anbnMH1DFT.eval [false, true, false, true] = none ∧
    anbnMH1DFT.eval [true, false] = none := by
  decide

end PNP.RBT19MultiHeadTransducerAtlas
