/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CartonES17TwoWayTwoTapeCore
import PNP.CartonES17ComplementationSepTheorem
import PNP.CartonES17CompositionNonClosureTheorem

/-!
# Carton–Exibard–Serre (2017): Two-Way Two-Tape Automata Atlas

Unified, zero-black-box public theorem bundle and kernel-checked `decide` witness suite for
Olivier Carton, Léo Exibard, and Olivier Serre, *Two-way Two-tape Automata* (DLT 2017,
`arXiv:1710.00213v1`), formalized over the clean automata infrastructure
(`PNP.RS59FiniteAutomataCore`, `PNP.RS59TwoWayCrossingTableCore`,
`PNP.Sipser80BackwardDFSCore`) with zero direct Mathlib imports in this atlas module.

## Contents

1. **`CartonES17CompletePackage` and `cartonES17_complete_atlas`:** Bundles every primary result of
   the paper — **`Theorem 1`** (non-closure of `2A2TA` under complementation for every finite
   alphabet with `|α| ≥ 2`), **`Lemma 2`** (`P` and its 2-bit encoding `P_2` lie in `2A2TA`),
   **`Lemma 3`** (`P` and `P_2` do not lie in `co-2A2TA`), **`Lemma 4`** (always-halting `2D2TA`
   and Boolean closure properties of `2D2TA`/`2N2TA`/`2A2TA`), **`Theorem 5`** (non-closure of
   `2D2TA`, `2N2TA`, and `2A2TA` under relational composition), **`Lemma 6`** (unique-image length
   bounds for `2D2TA`, `2N2TA`, and `2A2TA`), **`Lemma 7`** (`E ∈ 2D2TA`), and **`Lemma 8`**
   (synchronous relations lie in `2D2TA`) — together with five mechanized errata and
   negative-control receipts (`[CES17-E1]` through `[CES17-E4]` plus the `.Stay`-loop witness).
2. **Concrete kernel-checked `decide` witnesses:** Directly executes the concrete automata
   (`permAFA`, `phase2EqPermAFA`, `stayLoopDFA`, `incSyncDFA`, and `counterWord`) in the Lean
   kernel on explicit inputs, confirming both positive acceptance and negative-control rejections.
-/

namespace PNP.CartonES17TwoWayTwoTapeAtlas

open PNP.RS59FiniteAutomataCore
open PNP.CartonES17TwoWayTwoTapeCore
open PNP.CartonES17ComplementationSepTheorem
open PNP.CartonES17CompositionNonClosureTheorem

/-! ## Section 1: Unified Theorem Bundle -/

/-- Complete formalization package for Carton–Exibard–Serre (2017), *Two-way Two-tape Automata*,
combining `Theorem 1`, `Lemmas 2–4`, `Theorem 5`, `Lemmas 6–8`, and the five mechanized errata
and negative-control receipts. -/
structure CartonES17CompletePackage : Prop where
  -- `Lemma 4` (Section 5.1): `2D2TA` admits always-halting machines and forms a Boolean algebra,
  -- while `2N2TA` and `2A2TA` are closed under union and intersection, for every alphabet.
  lemma4_boolean_closure :
    ∀ {α : Type},
      (∀ R : List α → List α → Prop, In2D2TA R →
        ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (H : TwoWayTwoTapeDFA Q α),
          H.AlwaysHalts ∧ ∀ u v, H.Accepts u v ↔ R u v) ∧
      (∀ R : List α → List α → Prop, In2D2TA R → In2D2TA (fun u v => ¬ R u v)) ∧
      (∀ R₁ R₂ : List α → List α → Prop, In2D2TA R₁ → In2D2TA R₂ →
        In2D2TA (fun u v => R₁ u v ∨ R₂ u v)) ∧
      (∀ R₁ R₂ : List α → List α → Prop, In2D2TA R₁ → In2D2TA R₂ →
        In2D2TA (fun u v => R₁ u v ∧ R₂ u v)) ∧
      (∀ R₁ R₂ : List α → List α → Prop, In2N2TA R₁ → In2N2TA R₂ →
        In2N2TA (fun u v => R₁ u v ∨ R₂ u v)) ∧
      (∀ R₁ R₂ : List α → List α → Prop, In2N2TA R₁ → In2N2TA R₂ →
        In2N2TA (fun u v => R₁ u v ∧ R₂ u v)) ∧
      (∀ R₁ R₂ : List α → List α → Prop, In2A2TA R₁ → In2A2TA R₂ →
        In2A2TA (fun u v => R₁ u v ∨ R₂ u v)) ∧
      (∀ R₁ R₂ : List α → List α → Prop, In2A2TA R₁ → In2A2TA R₂ →
        In2A2TA (fun u v => R₁ u v ∧ R₂ u v))
  -- `Lemma 2` (Section 3): `permRel` (`P`) and its 2-bit encoding `permRelAlpha z₀ z₁` lie in
  -- `2A2TA` for any `z₀ ≠ z₁`.
  lemma2_perm_in_2A2TA :
    In2A2TA permRel ∧
    ∀ {α : Type} [DecidableEq α] {z₀ z₁ : α}, z₀ ≠ z₁ → In2A2TA (permRelAlpha z₀ z₁)
  -- `Lemma 3` (Section 4): Neither `permRel` (`P`) nor `permRelAlpha z₀ z₁` (`z₀ ≠ z₁`, over any
  -- finite alphabet `α`) lies in `co-2A2TA`.
  lemma3_perm_not_in_co2A2TA :
    ¬ InCo2A2TA permRel ∧
    ∀ {α : Type} [Fintype α] [DecidableEq α] {z₀ z₁ : α},
      z₀ ≠ z₁ → ¬ InCo2A2TA (permRelAlpha z₀ z₁)
  -- `Theorem 1` (Section 2): For every finite alphabet `α` with `|α| ≥ 2`, `2A2TA` is not closed
  -- under complementation.
  theorem1_not_closed_complementation :
    ∀ {α : Type} [Fintype α] [DecidableEq α],
      2 ≤ Fintype.card α →
      ∃ R : List α → List α → Prop, In2A2TA R ∧ ¬ In2A2TA (fun u v => ¬ R u v)
  -- `Lemma 6` for `2D2TA` (Section 5.2): Unique-image output-length bound
  -- `((|u| + 2)|Q| + 3)^((|u| + 2)|Q| + 3)`.
  lemma6_2D2TA_bound :
    ∀ {Q α : Type} [Fintype Q] [DecidableEq Q] (D : TwoWayTwoTapeDFA Q α) (u v : List α),
      D.Accepts u v → (∀ v', D.Accepts u v' → v' = v) →
      v.length <
        ((u.length + 2) * Fintype.card Q + 3) ^ ((u.length + 2) * Fintype.card Q + 3)
  -- `Lemma 6` for `2N2TA` (Section 5.2): Unique-image output-length bound
  -- `2^(((|u| + 2)|Q| + 1)^2)`.
  lemma6_2N2TA_bound :
    ∀ {Q α : Type} [Fintype Q] [DecidableEq Q] (N : TwoWayTwoTapeNFA Q α) (u v : List α),
      N.Accepts u v → (∀ v', N.Accepts u v' → v' = v) →
      v.length < 2 ^ (((u.length + 2) * Fintype.card Q + 1) ^ 2)
  -- `Lemma 6` for `2A2TA` (Section 5.2, zero-black-box): Unique-image output-length bound
  -- `2^(((|u| + 2)|Q| + 1) * 2^((|u| + 2)|Q|))`.
  lemma6_2A2TA_bound :
    ∀ {Q α : Type} [Fintype Q] [DecidableEq Q] (A : TwoWayTwoTapeAFA Q α) (u v : List α),
      A.Accepts u v → (∀ v', A.Accepts u v' → v' = v) →
      v.length <
        2 ^ (((u.length + 2) * Fintype.card Q + 1) * 2 ^ ((u.length + 2) * Fintype.card Q))
  -- `Lemma 8` (Section 5.2): Every synchronous binary relation `syncRel M` lies in `2D2TA`.
  lemma8_sync_in_2D2TA :
    ∀ {Q : Type} [Fintype Q] [DecidableEq Q] (M : RS59DFA Q (Bool × Bool)),
      In2D2TA (syncRel M)
  -- `Lemma 7` (Section 5.2): The binary-counter relation `counterRel` (`E`) lies in `2D2TA`.
  lemma7_counter_in_2D2TA : In2D2TA counterRel
  -- `Theorem 5` (Section 5.2): `2D2TA`, `2N2TA`, and `2A2TA` are not closed under relational
  -- composition (`E ∘ E` separates `2D2TA` and `2N2TA`; repaired triple `E ∘ E ∘ E` separates
  -- `2A2TA`).
  theorem5_not_closed_composition :
    (In2D2TA counterRel ∧ ¬ In2D2TA (relComp counterRel counterRel)) ∧
    (In2N2TA counterRel ∧ ¬ In2N2TA (relComp counterRel counterRel)) ∧
    (In2A2TA counterRel ∧ ¬ In2A2TA (relComp counterRel (relComp counterRel counterRel))) ∧
    ((¬ ∀ R₁ R₂ : List CounterSym → List CounterSym → Prop,
        In2D2TA R₁ → In2D2TA R₂ → In2D2TA (relComp R₁ R₂)) ∧
     (¬ ∀ R₁ R₂ : List CounterSym → List CounterSym → Prop,
        In2N2TA R₁ → In2N2TA R₂ → In2N2TA (relComp R₁ R₂)) ∧
     (¬ ∀ R₁ R₂ : List CounterSym → List CounterSym → Prop,
        In2A2TA R₁ → In2A2TA R₂ → In2A2TA (relComp R₁ R₂)))
  -- Formal `[CES17-E1]` receipt: Omitting right-half `⊣` acceptance in `phase2EqPermAFA` causes
  -- false rejection of the valid `n = 2` identity permutation.
  erratum_E1_receipt :
    (phase2EqPermAFA true).Accepts (List.replicate 2 .a)
      (encodePerm (Equiv.refl (Fin 2)) ++ [PermSym.mid] ++ encodePerm (Equiv.refl (Fin 2))) ∧
    ¬ (phase2EqPermAFA false).Accepts (List.replicate 2 .a)
      (encodePerm (Equiv.refl (Fin 2)) ++ [PermSym.mid] ++ encodePerm (Equiv.refl (Fin 2)))
  -- Formal `[CES17-E2]` receipt: For `n ≥ 1`, the tape-2 encoding of a permutation pair has exact
  -- length `2n² + 2n - 1` (exceeding `2n + 2` for `n ≥ 2`) with `$` at position `n² + n`.
  erratum_E2_receipt :
    ∀ {n : ℕ}, 1 ≤ n → ∀ (π : Equiv.Perm (Fin n)),
      (encodePerm π ++ [PermSym.mid] ++ encodePerm π).length = 2 * n * n + 2 * n - 1 ∧
      (2 ≤ n → 2 * n + 2 < (encodePerm π ++ [PermSym.mid] ++ encodePerm π).length)
  -- Formal `[CES17-E3]` receipt: For every `k ≥ 2` and `n ≥ 4`, `|(E ∘ E)(w)|` falls strictly below
  -- both `2^(2^(kn))` and `2^((m + 1) * 2^m)` (`m = (n + 2)k`), necessitating `E ∘ E ∘ E`.
  erratum_E3_receipt :
    ∀ {k n : ℕ}, 2 ≤ k → 4 ≤ n →
      let m := (n + 2) * k
      (counterWord (counterWord n).length).length < 2 ^ (2 ^ (k * n)) ∧
      2 ^ (2 ^ (k * n)) < 2 ^ ((m + 1) * 2 ^ m)
  -- Formal `[CES17-E4]` receipt: `incSyncDFA` rejects wraparound `(2^n - 1, 0)` and admits a valid
  -- `n`-bit successor iff `i ≤ 2^n - 2`.
  erratum_E4_receipt :
    ∀ (n : ℕ), 1 ≤ n →
      ¬ incSyncDFA.accepts ((bitsLSB n (2 ^ n - 1)).zip (bitsLSB n 0)) ∧
      ∀ i < 2 ^ n, (∃ j < 2 ^ n, incSyncDFA.accepts ((bitsLSB n i).zip (bitsLSB n j))) ↔
        i ≤ 2 ^ n - 2
  -- Negative-control `.Stay`-loop receipt: A `2D2TA` looping in `.Stay` through an accepting state
  -- is accepted by both `Accepts` and `stayClosure`.
  stayLoop_negative_control :
    stayLoopDFA.Accepts [] [] ∧
    stayClosure stayLoopDFA [] (false, ⟨0, by decide⟩) .leftEnd = .accept

/-- **Master Theorem (`cartonES17_complete_atlas`):** Complete zero-black-box formalization of
Carton–Exibard–Serre (2017), *Two-way Two-tape Automata*, unifying `Theorem 1`, `Lemmas 2–4`,
`Theorem 5`, `Lemmas 6–8`, and all five formal errata and negative-control receipts. -/
theorem cartonES17_complete_atlas : CartonES17CompletePackage where
  lemma4_boolean_closure := lemma4_closure_properties
  lemma2_perm_in_2A2TA := ⟨lemma2_permRel_in_2A2TA, fun hne => lemma2_permRelAlpha_in_2A2TA hne⟩
  lemma3_perm_not_in_co2A2TA :=
    ⟨lemma3_permRel_not_in_co2A2TA, fun hne => lemma3_permRelAlpha_not_in_co2A2TA hne⟩
  theorem1_not_closed_complementation := fun hcard => theorem1_2A2TA_not_closed_compl hcard
  lemma6_2D2TA_bound := fun D u v hacc huniq => lemma6_2D2TA_growth_bound D u v hacc huniq
  lemma6_2N2TA_bound := fun N u v hacc huniq => lemma6_2N2TA_growth_bound N u v hacc huniq
  lemma6_2A2TA_bound := fun A u v hacc huniq => lemma6_2A2TA_growth_bound A u v hacc huniq
  lemma8_sync_in_2D2TA := fun M => lemma8_sync_in_2D2TA M
  lemma7_counter_in_2D2TA := lemma7_counterRel_in_2D2TA
  theorem5_not_closed_composition :=
    ⟨theorem5_2D2TA_not_closed_comp,
     theorem5_2N2TA_not_closed_comp,
     ⟨theorem5_2A2TA_not_closed_comp.1, theorem5_2A2TA_not_closed_comp.2.1⟩,
     theorem5_not_closed_composition⟩
  erratum_E1_receipt := erratum_E1_missing_rightEnd_rejects_id2
  erratum_E2_receipt := fun hn π =>
    ⟨(erratum_E2_tape2_length_and_mid hn π).1, (erratum_E2_tape2_length_and_mid hn π).2.1⟩
  erratum_E3_receipt := fun hk hn => erratum_E3_EE_fails_2A2TA hk hn
  erratum_E4_receipt := fun n hn => erratum_E4_inc_overflow_at_pow2_sub_1 n hn
  stayLoop_negative_control := stayLoopAccepting_witness

/-! ## Section 2: Concrete Kernel-Checked `decide` Witnesses -/

/-- Explicit `n = 2` identity permutation tape-1 word `aa`. -/
def witnessU2 : List PermSym := [.a, .a]

/-- Explicit `n = 2` identity permutation tape-2 word `10 # 01 $ 10 # 01`. -/
def witnessV2Id : List PermSym :=
  [.b1, .b0, .sep, .b0, .b1, .mid, .b1, .b0, .sep, .b0, .b1]

/-- Explicit `n = 2` mismatched permutation pair tape-2 word `10 # 01 $ 01 # 10` (identity vs swap). -/
def witnessV2Diff : List PermSym :=
  [.b1, .b0, .sep, .b0, .b1, .mid, .b0, .b1, .sep, .b1, .b0]

/-- Kernel-checked `decide` witness: `permAFA` accepts the `n = 0` empty-permutation pair `([], [$])`
directly via `attractorBool`. -/
theorem decide_witness_permAFA_n0 :
    attractorBool permAFA [] [.mid] 8 (initCfg 0 1 (.inl .s0)) = true := by
  decide

/-- Derived acceptance of `([], [$])` by `permAFA` via the `decide` attractor witness. -/
theorem witness_permAFA_accepts_n0 : permAFA.Accepts [] [.mid] :=
  ⟨.inl .s0, rfl, attractorBool_sound permAFA [] [.mid] 8 _ decide_witness_permAFA_n0⟩

/-- Kernel-checked `decide` witness (`[CES17-E1]` positive vs negative control): on the explicit
`n = 2` identity permutation `(witnessU2, witnessV2Id)`, the repaired `phase2EqPermAFA true`
reaches acceptance in `40` attractor steps while the buggy `phase2EqPermAFA false` (omitting right-
half `⊣` acceptance) does not, and `phase2EqPermAFA true` rejects the mismatched pair
`(witnessU2, witnessV2Diff)`. -/
theorem decide_witness_phase2_n2_controls :
    attractorBool (phase2EqPermAFA true) witnessU2 witnessV2Id 40 (initCfg 2 11 .init) = true ∧
    attractorBool (phase2EqPermAFA false) witnessU2 witnessV2Id 40 (initCfg 2 11 .init) = false ∧
    attractorBool (phase2EqPermAFA true) witnessU2 witnessV2Diff 40 (initCfg 2 11 .init) = false := by
  decide

/-- Kernel-checked `decide` witness: the full 8-way intersection `permAFA` accepts the explicit
`n = 2` identity permutation `(witnessU2, witnessV2Id)` in `50` attractor steps. -/
theorem decide_witness_permAFA_n2_id :
    attractorBool permAFA witnessU2 witnessV2Id 50 (initCfg 2 11 (.inr .root)) = true := by
  decide

/-- Derived acceptance of the explicit `n = 2` identity permutation by `permAFA`, obtained directly
from kernel evaluation of `attractorBool`. -/
theorem witness_permAFA_accepts_n2_id : permAFA.Accepts witnessU2 witnessV2Id :=
  ⟨.inr .root, rfl,
   attractorBool_sound permAFA witnessU2 witnessV2Id 50 _ decide_witness_permAFA_n2_id⟩

/-- Kernel-checked `decide` witness for the `.Stay`-loop negative control: `stayClosure` classifies
an accepting `.Stay`-loop as `.accept` rather than `.reject`. -/
theorem decide_witness_stayLoop :
    stayClosure stayLoopDFA [] (false, ⟨0, by decide⟩) .leftEnd = .accept := by
  decide

/-- Kernel-checked `decide` witness for `[CES17-E4]` (2-bit LSB increment vs overflow): `incSyncDFA`
accepts `1 → 2` (`(true, false)` paired with `(false, true)`) and rejects the wraparound `3 → 0`
(`(true, true)` paired with `(false, false)`). -/
theorem decide_witness_incSyncDFA_E4 :
    incSyncDFA.accept (incSyncDFA.eval ((bitsLSB 2 1).zip (bitsLSB 2 2))) = true ∧
    incSyncDFA.accept (incSyncDFA.eval ((bitsLSB 2 3).zip (bitsLSB 2 0))) = false := by
  decide

/-- Kernel-checked `decide` witness for concrete `counterWord` encoding at `n = 2` (`4` LSB blocks
`00, 10, 01, 11`, length `13`) and at `n = 4` (length `81`), together with the `[CES17-E3]` numeric
witness at `(k = 2, n = 4)`: `|(E ∘ E)(w)| = 82 * 2^81 + 1 < 2^(2^(2 * 4)) = 2^256`. -/
theorem decide_witness_counterWord_and_E3 :
    counterWord 2 =
      [.hash, .b0, .b0, .hash, .b1, .b0, .hash, .b0, .b1, .hash, .b1, .b1, .hash] ∧
    (counterWord 4).length = 81 ∧
    82 * 2 ^ 81 + 1 < 2 ^ (2 ^ (2 * 4)) := by
  decide

end PNP.CartonES17TwoWayTwoTapeAtlas
