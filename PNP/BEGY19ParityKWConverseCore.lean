/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HHLAffineSubspaceFourierCore
import PNP.KRWBlockCompositionCore

/-!
# General-Alphabet Feedback Protocols, `GF(2)` Orthogonality, and `1/5` `KW_par` Impossibility (BEGY '19 §2–§3)

This module formalizes Sections 2–3 of Mark Braverman, Klim Efremenko, Ran Gelles, and
Michael A. Yitayew, *Optimal Short-Circuit Resilient Formulas* (*CCC 2019*, LIPIcs Vol. 137,
pp. 10:1–10:22, `https://doi.org/10.4230/LIPIcs.CCC.2019.10`; full version `arXiv:1807.05014v2`,
`https://doi.org/10.48550/arXiv.1807.05014`):

1. **General `Σ`-Alphabet Interactive Protocols with Noiseless Feedback (`§2`, `Def 2.1`):**
   - Models interactive protocol trees `FeedbackProto X Y Sigma Out` where speaker order may depend
     arbitrarily on the shared received transcript `List Sigma` (noiseless feedback).
   - Models path-indexed noise patterns `NoisePattern Sigma := List Sigma → Option Sigma` and
     `(a, b)`-corruptions (`IsPathABBudget`), bounding Alice-corruptions and Bob-corruptions
     along every root-to-leaf path.
2. **`GF(2)` Orthogonal-Complement Lemma (`Claim 3.1`):**
   - Over `Assignment n = (Fin n → Bool)` via `PNP.HHLAffineSubspaceFourierCore`, proves:
     * `claim_3_1_dot_one`: `|Y| ≥ 2^(n/2) + n/2 + 2` yields distinct `y₁, y₂ ∈ Y` with `⟨y₁, y₂⟩ = 1`.
     * `claim_3_1_dot_zero`: `|Y| ≥ 2^((n+1)/2) + (n+1)/2 + 2` yields distinct `y₁, y₂ ∈ Y` with
       `⟨y₁, y₂⟩ = 0` (and for even `n`, threshold `2^(n/2) + n/2 + 2` suffices).
3. **Confusion Quadruple (`Claim 3.3`, Repaired `[BEGY-E6]`):**
   - Mechanizes `makeConfusedX'` (`x'_i = y_i` when `y_i = y'_i`, `x'_i = !x_i` when `y_i ≠ y'_i`)
     satisfying parity preservation and disjoint `KW_par` outputs (`claim_3_3_repaired`).
   - Certifies the `[BEGY-E6]` counterexample (`x = 0000, y = 1100, y' = 0011`) refuting the
     erroneous `x'_i = x_i` branch (`begy_e6_counterexample`).
4. **Repaired `Lemma 3.2` (`[BEGY-E3]`) & `Theorem 3.4` (`1/5` `KW_par` Impossibility):**
   - Certifies exact `decide` arithmetic witnesses for `[BEGY-E3]` at `n = 9` (`266 > 256`),
     `n = 10` (`390 ≤ 512`), `n = 12` (`1080 > 1024`), and `n = 13` (`1440 ≤ 2048`), and proves the
     general `n ≥ 10` cube threshold as well as the `n ≥ 13` averaging threshold accounting for
     `|Y| = 2^(n-1)` (`|Y'| ≥ 2^(n-2)`).
   - Proves `begy_theorem_3_4` (`n ≥ 13`, `5 ∣ r`, `(2 * |Sigma|)^(6 * r) < 2^(5 * n)`),
     `begy_theorem_3_4_general` (`b = (r + 4) / 5`), and execution-level `begy_theorem_3_4_exec`
     via the 4-stage transcript `T = T_1 T_2 T_3 T_4`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BEGY19ParityKWConverseCore

open PNP.FiniteSearch (Assignment)
open PNP.XORCommFourierSparsityCore
  (vecZero vecXor vecZMod zmodToVec vecZModEquiv vecZMod_xor vecZMod_injective
    vecXor_comm vecXor_assoc vecXor_self
    f2Dot f2Dot_comm f2Dot_zero_left f2Dot_zero_right f2Dot_xor_left f2Dot_xor_right)
open PNP.HHLAffineSubspaceFourierCore
  (LinearSubspace subspaceDim orthComp mem_orthComp subspaceDim_add_orthComp card_linearSubspace)

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ## Section 1: General `Σ`-Alphabet Interactive Feedback Protocols & `(α, β)`-Corruptions -/

/-- Communicating party identity in a two-party interactive protocol. -/
inductive Party where
  | alice
  | bob
  deriving DecidableEq, Repr

/-- Interactive `Σ`-alphabet protocol tree between Alice (`X`) and Bob (`Y`) with noiseless
feedback and arbitrary transcript-dependent speaking order. -/
inductive FeedbackProto (X Y Sigma Out : Type) where
  | leaf (out : Out)
  | alice (send : X → Sigma) (next : Sigma → FeedbackProto X Y Sigma Out)
  | bob (send : Y → Sigma) (next : Sigma → FeedbackProto X Y Sigma Out)

/-- Path-indexed channel noise pattern: `none` denotes uncorrupted transmission (`*`), while
`some σ'` overwrites the transmitted symbol at received history `hist` with `σ'`. -/
abbrev NoisePattern (Sigma : Type) : Type := List Sigma → Option Sigma

/-- Maximum root-to-leaf path length `|π|` of a `FeedbackProto` when `Sigma` is finite. -/
def FeedbackProto.depth {X Y Sigma Out : Type} [Fintype Sigma] :
    FeedbackProto X Y Sigma Out → Nat
  | .leaf _ => 0
  | .alice _ next => (Finset.univ.sup fun σ => (next σ).depth) + 1
  | .bob _ next => (Finset.univ.sup fun σ => (next σ).depth) + 1

/-- Execute a `FeedbackProto` starting from received history prefix `hist` under inputs `(x, y)`
and noise `E`, returning `(output, suffixRecvTrace, aliceCorruptCount, bobCorruptCount)`. -/
def FeedbackProto.execFrom {X Y Sigma Out : Type} [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (x : X) (y : Y)
    (hist : List Sigma) : Out × List Sigma × Nat × Nat :=
  match π with
  | .leaf out => (out, [], 0, 0)
  | .alice send next =>
      let sent := send x
      let recv := match E hist with | none => sent | some σ' => σ'
      let cA := match E hist with | none => 0 | some σ' => if σ' = sent then 0 else 1
      let sub := (next recv).execFrom E x y (hist ++ [recv])
      (sub.1, recv :: sub.2.1, cA + sub.2.2.1, sub.2.2.2)
  | .bob send next =>
      let sent := send y
      let recv := match E hist with | none => sent | some σ' => σ'
      let cB := match E hist with | none => 0 | some σ' => if σ' = sent then 0 else 1
      let sub := (next recv).execFrom E x y (hist ++ [recv])
      (sub.1, recv :: sub.2.1, sub.2.2.1, cB + sub.2.2.2)

/-- Output of `FeedbackProto` `π` on `(x, y)` under noise `E`. -/
def FeedbackProto.run {X Y Sigma Out : Type} [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (x : X) (y : Y) : Out :=
  (π.execFrom E x y []).1

/-- Sequence of received channel symbols along the execution of `π` on `(x, y)` under `E`. -/
def FeedbackProto.recvTrace {X Y Sigma Out : Type} [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (x : X) (y : Y) : List Sigma :=
  (π.execFrom E x y []).2.1

/-- Number of Alice transmissions altered by `E` along the execution on `(x, y)`. -/
def FeedbackProto.aliceCorruptions {X Y Sigma Out : Type} [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (x : X) (y : Y) : Nat :=
  (π.execFrom E x y []).2.2.1

/-- Number of Bob transmissions altered by `E` along the execution on `(x, y)`. -/
def FeedbackProto.bobCorruptions {X Y Sigma Out : Type} [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (x : X) (y : Y) : Nat :=
  (π.execFrom E x y []).2.2.2

/-- The no-noise pattern (`*` at every node). -/
def noNoise (Sigma : Type) : NoisePattern Sigma := fun _ => none

/-- Length of `recvTrace` never exceeds `π.depth`. -/
theorem FeedbackProto.recvTrace_length_le_depth {X Y Sigma Out : Type}
    [Fintype Sigma] [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (x : X) (y : Y)
    (hist : List Sigma) :
    (π.execFrom E x y hist).2.1.length ≤ π.depth := by
  induction π generalizing hist with
  | leaf _ => exact Nat.le_refl 0
  | alice send next ih =>
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.execFrom, FeedbackProto.depth, hE, List.length]
          have hsub := ih (send x) (hist ++ [send x])
          have hsup : (next (send x)).depth ≤ Finset.univ.sup (fun σ => (next σ).depth) :=
            Finset.le_sup (f := fun σ => (next σ).depth) (Finset.mem_univ (send x))
          omega
      | some σ' =>
          simp only [FeedbackProto.execFrom, FeedbackProto.depth, hE, List.length]
          have hsub := ih σ' (hist ++ [σ'])
          have hsup : (next σ').depth ≤ Finset.univ.sup (fun σ => (next σ).depth) :=
            Finset.le_sup (f := fun σ => (next σ).depth) (Finset.mem_univ σ')
          omega
  | bob send next ih =>
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.execFrom, FeedbackProto.depth, hE, List.length]
          have hsub := ih (send y) (hist ++ [send y])
          have hsup : (next (send y)).depth ≤ Finset.univ.sup (fun σ => (next σ).depth) :=
            Finset.le_sup (f := fun σ => (next σ).depth) (Finset.mem_univ (send y))
          omega
      | some σ' =>
          simp only [FeedbackProto.execFrom, FeedbackProto.depth, hE, List.length]
          have hsub := ih σ' (hist ++ [σ'])
          have hsup : (next σ').depth ≤ Finset.univ.sup (fun σ => (next σ).depth) :=
            Finset.le_sup (f := fun σ => (next σ).depth) (Finset.mem_univ σ')
          omega

/-- Count of Alice and Bob rounds in the first `k` received symbols of `π`. -/
def FeedbackProto.countSpeakersPrefix {X Y Sigma Out : Type}
    (π : FeedbackProto X Y Sigma Out) (trace : List Sigma) : Nat × Nat :=
  match π, trace with
  | .leaf _, _ => (0, 0)
  | _, [] => (0, 0)
  | .alice _ next, σ :: rest =>
      let (a, b) := (next σ).countSpeakersPrefix rest
      (a + 1, b)
  | .bob _ next, σ :: rest =>
      let (a, b) := (next σ).countSpeakersPrefix rest
      (a, b + 1)

/-- Total speaker counts in `countSpeakersPrefix` never exceed `trace.length`. -/
theorem FeedbackProto.countSpeakersPrefix_sum_le {X Y Sigma Out : Type} :
    ∀ (π : FeedbackProto X Y Sigma Out) (trace : List Sigma),
      (π.countSpeakersPrefix trace).1 + (π.countSpeakersPrefix trace).2 ≤ trace.length
  | .leaf _, _ => Nat.zero_le _
  | .alice _ _, [] => Nat.zero_le _
  | .bob _ _, [] => Nat.zero_le _
  | .alice _ next, σ :: rest => by
      have ih := (next σ).countSpeakersPrefix_sum_le rest
      dsimp only [FeedbackProto.countSpeakersPrefix, List.length]
      omega
  | .bob _ next, σ :: rest => by
      have ih := (next σ).countSpeakersPrefix_sum_le rest
      dsimp only [FeedbackProto.countSpeakersPrefix, List.length]
      omega

/-- `countSpeakersPrefix` depends only on `trace.take k` after truncation. -/
theorem FeedbackProto.countSpeakersPrefix_take_congr {X Y Sigma Out : Type} :
    ∀ (π : FeedbackProto X Y Sigma Out) (k : Nat) (t₁ t₂ : List Sigma),
      t₁.take k = t₂.take k →
      π.countSpeakersPrefix (t₁.take k) = π.countSpeakersPrefix (t₂.take k) := by
  intro π k t₁ t₂ heq
  rw [heq]

/-- Path-wise `(a, b)`-corruption predicate: on every path through `π` starting at `hist`, `E`
has at most `a` non-`none` entries at Alice nodes and at most `b` at Bob nodes. -/
def FeedbackProto.IsPathABBudget {X Y Sigma Out : Type}
    (π : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (a b : Nat)
    (hist : List Sigma := []) : Prop :=
  match π with
  | .leaf _ => True
  | .alice _ next =>
      match E hist with
      | none => ∀ σ : Sigma, (next σ).IsPathABBudget E a b (hist ++ [σ])
      | some σ' => 1 ≤ a ∧ (next σ').IsPathABBudget E (a - 1) b (hist ++ [σ']) ∧
          ∀ σ ≠ σ', (next σ).IsPathABBudget E a b (hist ++ [σ])
  | .bob _ next =>
      match E hist with
      | none => ∀ σ : Sigma, (next σ).IsPathABBudget E a b (hist ++ [σ])
      | some σ' => 1 ≤ b ∧ (next σ').IsPathABBudget E a (b - 1) (hist ++ [σ']) ∧
          ∀ σ ≠ σ', (next σ).IsPathABBudget E a b (hist ++ [σ])

/-- Every static path-wise `(a, b)`-corruption satisfies the execution-level `(a, b)`-budget on
every `(x, y)`. -/
theorem FeedbackProto.execFrom_corruptions_le_of_pathBudget {X Y Sigma Out : Type} [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (x : X) (y : Y)
    {a b : Nat} (hist : List Sigma) (h : π.IsPathABBudget E a b hist) :
    (π.execFrom E x y hist).2.2.1 ≤ a ∧ (π.execFrom E x y hist).2.2.2 ≤ b := by
  induction π generalizing a b hist with
  | leaf _ => exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  | alice send next ih =>
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h
          simp only [FeedbackProto.execFrom, hE]
          have ih0 := ih (send x) (hist ++ [send x]) (h (send x))
          omega
      | some σ' =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h
          simp only [FeedbackProto.execFrom, hE]
          obtain ⟨ha1, hsub, _⟩ := h
          have ih0 := ih σ' (hist ++ [σ']) hsub
          split_ifs <;> omega
  | bob send next ih =>
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h
          simp only [FeedbackProto.execFrom, hE]
          have ih0 := ih (send y) (hist ++ [send y]) (h (send y))
          omega
      | some σ' =>
          simp only [FeedbackProto.IsPathABBudget, hE] at h
          simp only [FeedbackProto.execFrom, hE]
          obtain ⟨hb1, hsub, _⟩ := h
          have ih0 := ih σ' (hist ++ [σ']) hsub
          split_ifs <;> omega

/-- A `FeedbackProto` solves ternary relation `R ⊆ X × Y × Out` despite `(a, b)`-corruptions
if for every `(x, y)` and every path-wise `(a, b)`-corruption `E`, `R x y (π.run E x y)` holds. -/
def FeedbackProto.SolvesRelDespite {X Y Sigma Out : Type} [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (R : X → Y → Out → Prop) (a b : Nat) : Prop :=
  ∀ (x : X) (y : Y) (E : NoisePattern Sigma),
    π.IsPathABBudget E a b [] → R x y (π.run E x y)

/-- Execution-level `(a, b)`-budget resilience (stronger hypothesis than `SolvesRelDespite`, so
impossibility against `SolvesRelDespite` immediately yields impossibility against
`SolvesRelExecDespite`). -/
def FeedbackProto.SolvesRelExecDespite {X Y Sigma Out : Type} [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (R : X → Y → Out → Prop) (a b : Nat) : Prop :=
  ∀ (x : X) (y : Y) (E : NoisePattern Sigma),
    π.aliceCorruptions E x y ≤ a → π.bobCorruptions E x y ≤ b → R x y (π.run E x y)

/-- Every `SolvesRelExecDespite` protocol is also `SolvesRelDespite`. -/
theorem FeedbackProto.solvesRelExecDespite_implies_solvesRelDespite {X Y Sigma Out : Type}
    [DecidableEq Sigma] {π : FeedbackProto X Y Sigma Out} {R : X → Y → Out → Prop} {a b : Nat}
    (h : π.SolvesRelExecDespite R a b) : π.SolvesRelDespite R a b := by
  intro x y E hpath
  have hb := π.execFrom_corruptions_le_of_pathBudget E x y [] hpath
  exact h x y E hb.1 hb.2

/-- Swap the roles of Alice and Bob in a `FeedbackProto` (used for symmetry in `Lemma 3.2` and
`Theorem 3.4`). -/
def FeedbackProto.swapParties {X Y Sigma Out : Type} :
    FeedbackProto X Y Sigma Out → FeedbackProto Y X Sigma Out
  | .leaf out => .leaf out
  | .alice send next => .bob send (fun σ => (next σ).swapParties)
  | .bob send next => .alice send (fun σ => (next σ).swapParties)

/-- Swapping parties preserves protocol depth. -/
theorem FeedbackProto.depth_swapParties {X Y Sigma Out : Type} [Fintype Sigma]
    (π : FeedbackProto X Y Sigma Out) :
    π.swapParties.depth = π.depth := by
  induction π with
  | leaf _ => rfl
  | alice _ next ih =>
      dsimp only [FeedbackProto.swapParties, FeedbackProto.depth]
      congr 1; exact Finset.sup_congr rfl fun σ _ => ih σ
  | bob _ next ih =>
      dsimp only [FeedbackProto.swapParties, FeedbackProto.depth]
      congr 1; exact Finset.sup_congr rfl fun σ _ => ih σ

/-- Swapping parties preserves `execFrom` while swapping `(x, y)` and `(cA, cB)`. -/
theorem FeedbackProto.execFrom_swapParties {X Y Sigma Out : Type} [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (x : X) (y : Y)
    (hist : List Sigma) :
    let r := π.swapParties.execFrom E y x hist
    let r0 := π.execFrom E x y hist
    r.1 = r0.1 ∧ r.2.1 = r0.2.1 ∧ r.2.2.1 = r0.2.2.2 ∧ r.2.2.2 = r0.2.2.1 := by
  induction π generalizing hist with
  | leaf _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | alice send next ih =>
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.swapParties, FeedbackProto.execFrom, hE, Nat.zero_add]
          have hsub := ih (send x) (hist ++ [send x])
          exact ⟨hsub.1, congrArg _ hsub.2.1, hsub.2.2.1, hsub.2.2.2⟩
      | some σ' =>
          simp only [FeedbackProto.swapParties, FeedbackProto.execFrom, hE]
          have hsub := ih σ' (hist ++ [σ'])
          refine ⟨hsub.1, congrArg _ hsub.2.1, hsub.2.2.1, ?_⟩
          omega
  | bob send next ih =>
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.swapParties, FeedbackProto.execFrom, hE, Nat.zero_add]
          have hsub := ih (send y) (hist ++ [send y])
          exact ⟨hsub.1, congrArg _ hsub.2.1, hsub.2.2.1, hsub.2.2.2⟩
      | some σ' =>
          simp only [FeedbackProto.swapParties, FeedbackProto.execFrom, hE]
          have hsub := ih σ' (hist ++ [σ'])
          refine ⟨hsub.1, congrArg _ hsub.2.1, ?_, hsub.2.2.2⟩
          omega

/-- Swapping parties swaps the `(a, b)` path-budget parameters. -/
theorem FeedbackProto.isPathABBudget_swapParties {X Y Sigma Out : Type}
    (π : FeedbackProto X Y Sigma Out) (E : NoisePattern Sigma) (a b : Nat)
    (hist : List Sigma) :
    π.swapParties.IsPathABBudget E b a hist ↔ π.IsPathABBudget E a b hist := by
  induction π generalizing a b hist with
  | leaf _ => exact Iff.rfl
  | alice _ next ih =>
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.swapParties, FeedbackProto.IsPathABBudget, hE]
          exact ⟨fun h σ => (ih σ a b _).mp (h σ), fun h σ => (ih σ a b _).mpr (h σ)⟩
      | some σ' =>
          simp only [FeedbackProto.swapParties, FeedbackProto.IsPathABBudget, hE]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, (ih σ' (a - 1) b _).mp h2,
              fun σ hs => (ih σ a b _).mp (h3 σ hs)⟩,
            fun ⟨h1, h2, h3⟩ => ⟨h1, (ih σ' (a - 1) b _).mpr h2,
              fun σ hs => (ih σ a b _).mpr (h3 σ hs)⟩⟩
  | bob _ next ih =>
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.swapParties, FeedbackProto.IsPathABBudget, hE]
          exact ⟨fun h σ => (ih σ a b _).mp (h σ), fun h σ => (ih σ a b _).mpr (h σ)⟩
      | some σ' =>
          simp only [FeedbackProto.swapParties, FeedbackProto.IsPathABBudget, hE]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, (ih σ' a (b - 1) _).mp h2,
              fun σ hs => (ih σ a b _).mp (h3 σ hs)⟩,
            fun ⟨h1, h2, h3⟩ => ⟨h1, (ih σ' a (b - 1) _).mpr h2,
              fun σ hs => (ih σ a b _).mpr (h3 σ hs)⟩⟩

/-- Input-coordinate map on a `FeedbackProto`. -/
def FeedbackProto.mapInputs {X Y X' Y' Sigma Out : Type}
    (fX : X' → X) (fY : Y' → Y) :
    FeedbackProto X Y Sigma Out → FeedbackProto X' Y' Sigma Out
  | .leaf out => .leaf out
  | .alice send next => .alice (fun x' => send (fX x')) (fun σ => (next σ).mapInputs fX fY)
  | .bob send next => .bob (fun y' => send (fY y')) (fun σ => (next σ).mapInputs fX fY)

/-- Mapping inputs preserves protocol depth. -/
theorem FeedbackProto.depth_mapInputs {X Y X' Y' Sigma Out : Type} [Fintype Sigma]
    (fX : X' → X) (fY : Y' → Y) (π : FeedbackProto X Y Sigma Out) :
    (π.mapInputs fX fY).depth = π.depth := by
  induction π with
  | leaf _ => rfl
  | alice _ next ih =>
      dsimp only [FeedbackProto.mapInputs, FeedbackProto.depth]
      congr 1; exact Finset.sup_congr rfl fun σ _ => ih σ
  | bob _ next ih =>
      dsimp only [FeedbackProto.mapInputs, FeedbackProto.depth]
      congr 1; exact Finset.sup_congr rfl fun σ _ => ih σ

/-- Mapping inputs commutes with `execFrom`. -/
theorem FeedbackProto.execFrom_mapInputs {X Y X' Y' Sigma Out : Type} [DecidableEq Sigma]
    (fX : X' → X) (fY : Y' → Y) (π : FeedbackProto X Y Sigma Out)
    (E : NoisePattern Sigma) (x' : X') (y' : Y') (hist : List Sigma) :
    (π.mapInputs fX fY).execFrom E x' y' hist = π.execFrom E (fX x') (fY y') hist := by
  induction π generalizing hist with
  | leaf _ => rfl
  | alice send next ih =>
      dsimp only [FeedbackProto.mapInputs, FeedbackProto.execFrom]
      cases E hist <;> simp [ih]
  | bob send next ih =>
      dsimp only [FeedbackProto.mapInputs, FeedbackProto.execFrom]
      cases E hist <;> simp [ih]

/-- Mapping inputs preserves `IsPathABBudget`. -/
theorem FeedbackProto.isPathABBudget_mapInputs {X Y X' Y' Sigma Out : Type}
    (fX : X' → X) (fY : Y' → Y) (π : FeedbackProto X Y Sigma Out)
    (E : NoisePattern Sigma) (a b : Nat) (hist : List Sigma) :
    (π.mapInputs fX fY).IsPathABBudget E a b hist ↔ π.IsPathABBudget E a b hist := by
  induction π generalizing a b hist with
  | leaf _ => exact Iff.rfl
  | alice _ next ih =>
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.mapInputs, FeedbackProto.IsPathABBudget, hE]
          exact ⟨fun h σ => (ih σ a b _).mp (h σ), fun h σ => (ih σ a b _).mpr (h σ)⟩
      | some σ' =>
          simp only [FeedbackProto.mapInputs, FeedbackProto.IsPathABBudget, hE]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, (ih σ' (a - 1) b _).mp h2,
              fun σ hs => (ih σ a b _).mp (h3 σ hs)⟩,
            fun ⟨h1, h2, h3⟩ => ⟨h1, (ih σ' (a - 1) b _).mpr h2,
              fun σ hs => (ih σ a b _).mpr (h3 σ hs)⟩⟩
  | bob _ next ih =>
      cases hE : E hist with
      | none =>
          simp only [FeedbackProto.mapInputs, FeedbackProto.IsPathABBudget, hE]
          exact ⟨fun h σ => (ih σ a b _).mp (h σ), fun h σ => (ih σ a b _).mpr (h σ)⟩
      | some σ' =>
          simp only [FeedbackProto.mapInputs, FeedbackProto.IsPathABBudget, hE]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, (ih σ' a (b - 1) _).mp h2,
              fun σ hs => (ih σ a b _).mp (h3 σ hs)⟩,
            fun ⟨h1, h2, h3⟩ => ⟨h1, (ih σ' a (b - 1) _).mpr h2,
              fun σ hs => (ih σ a b _).mpr (h3 σ hs)⟩⟩

/-! ## Section 2: Binary Parity, `KW_par`, and `GF(2)` Orthogonal Complement (`Claim 3.1`) -/

/-- Binary parity `par(x) = ⨁_{i : Fin n} x_i` on `Assignment n`. -/
def vecParity {n : Nat} (x : Assignment n) : Bool :=
  (List.finRange n).foldl (fun acc i => xor acc (x i)) false

private theorem foldl_xor_init {n : Nat} (l : List (Fin n)) (x : Assignment n) (b : Bool) :
    l.foldl (fun acc i => xor acc (x i)) b = xor b (l.foldl (fun acc i => xor acc (x i)) false) := by
  induction l generalizing b with
  | nil => simp
  | cons a rest ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor b (x a)), ih (x a), Bool.xor_assoc]

/-- Parity distributes over bitwise XOR (`vecXor`). -/
theorem vecParity_xor {n : Nat} (x y : Assignment n) :
    vecParity (vecXor x y) = xor (vecParity x) (vecParity y) := by
  dsimp only [vecParity]
  suffices h : ∀ (l : List (Fin n)) (b₁ b₂ : Bool),
      l.foldl (fun acc i => xor acc (xor (x i) (y i))) (xor b₁ b₂) =
        xor (l.foldl (fun acc i => xor acc (x i)) b₁)
            (l.foldl (fun acc i => xor acc (y i)) b₂) from
    h (List.finRange n) false false
  intro l
  induction l with
  | nil => intro b₁ b₂; rfl
  | cons a rest ih =>
      intro b₁ b₂
      simp only [List.foldl_cons]
      have h1 : xor (xor b₁ b₂) (xor (x a) (y a)) = xor (xor b₁ (x a)) (xor b₂ (y a)) := by
        cases b₁ <;> cases b₂ <;> cases x a <;> cases y a <;> rfl
      rw [h1]
      exact ih (xor b₁ (x a)) (xor b₂ (y a))

/-- `vecParity` of the all-`false` vector is `false`. -/
@[simp] theorem vecParity_zero (n : Nat) : vecParity (vecZero n) = false := by
  dsimp only [vecParity, vecZero]
  suffices h : ∀ l : List (Fin n), l.foldl (fun acc _ => xor acc false) false = false from
    h (List.finRange n)
  intro l
  induction l with
  | nil => rfl
  | cons _ rest ih => simp [ih]

/-- `vecParity` of `Fin.snoc y true` flips `vecParity y`. -/
theorem vecParity_snoc_true {n : Nat} (y : Assignment n) :
    vecParity (Fin.snoc y true) = !(vecParity y) := by
  dsimp only [vecParity]
  have hrange : List.finRange (n + 1) =
      (List.finRange n).map Fin.castSucc ++ [Fin.last n] := by
    apply List.ext_getElem
    · simp
    · intro k hk1 _
      simp only [List.length_finRange] at hk1
      by_cases hkn : k < n
      · simp [List.getElem_append_left, hkn]
      · have hkeq : k = n := by omega
        subst hkeq; simp [Fin.last]
  rw [hrange, List.foldl_append, List.foldl_cons, List.foldl_nil, List.foldl_map]
  simp only [Function.comp_def, Fin.snoc_castSucc, Fin.snoc_last]
  cases ((List.finRange n).foldl (fun acc i => xor acc (y i)) false) <;> rfl

private theorem dotProduct_vecZMod_snoc_true {n : Nat} (y₁ y₂ : Assignment n) :
    dotProduct (vecZMod (@Fin.snoc n (fun _ => Bool) y₁ true))
        (vecZMod (@Fin.snoc n (fun _ => Bool) y₂ true)) =
      dotProduct (vecZMod y₁) (vecZMod y₂) + 1 := by
  dsimp only [dotProduct, vecZMod]
  rw [Fin.sum_univ_castSucc]
  have hcast : (∑ i : Fin n,
      (if (@Fin.snoc n (fun _ => Bool) y₁ true) i.castSucc = true then (1 : ZMod 2) else 0) *
      (if (@Fin.snoc n (fun _ => Bool) y₂ true) i.castSucc = true then (1 : ZMod 2) else 0)) =
      ∑ i : Fin n,
      (if y₁ i = true then (1 : ZMod 2) else 0) *
      (if y₂ i = true then (1 : ZMod 2) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.snoc_castSucc]
  rw [hcast, Fin.snoc_last, Fin.snoc_last]
  simp

/-- `f2Dot` on `Fin.snoc y₁ true` and `Fin.snoc y₂ true` flips `f2Dot y₁ y₂`. -/
theorem f2Dot_snoc_true {n : Nat} (y₁ y₂ : Assignment n) :
    f2Dot (@Fin.snoc n (fun _ => Bool) y₁ true) (@Fin.snoc n (fun _ => Bool) y₂ true) =
      !(f2Dot y₁ y₂) := by
  dsimp only [f2Dot]
  rw [dotProduct_vecZMod_snoc_true]
  set s : ZMod 2 := dotProduct (vecZMod y₁) (vecZMod y₂)
  rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) s with hs | hs <;> simp [hs]

/-- `vecParity (fun i => !(x i))` flips `vecParity x` iff `n % 2 = 1`. -/
theorem vecParity_not {n : Nat} (x : Assignment n) :
    vecParity (fun i => !(x i)) = xor (vecParity x) (decide (n % 2 = 1)) := by
  have hnot : (fun i : Fin n => !(x i)) = vecXor x (fun _ => true) := by
    funext i; simp [vecXor]
  rw [hnot, vecParity_xor]
  congr 1
  dsimp only [vecParity]
  suffices h : ∀ (l : List (Fin n)) (b : Bool),
      l.foldl (fun acc _ => xor acc true) b = xor b (decide (l.length % 2 = 1)) by
    simpa using h (List.finRange n) false
  intro l
  induction l with
  | nil => intro b; simp
  | cons _ rest ih =>
      intro b
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (xor b true)]
      have hmod : (rest.length + 1) % 2 = 1 ↔ rest.length % 2 ≠ 1 := by omega
      cases b <;> by_cases hr : rest.length % 2 = 1 <;> simp [hr, hmod]

/-- Flipping coordinate `0` flips `vecParity` when `0 < n`. -/
theorem vecParity_flipZero {n : Nat} (hn : 0 < n) (x : Assignment n) :
    vecParity (Function.update x ⟨0, hn⟩ (!(x ⟨0, hn⟩))) = !(vecParity x) := by
  have hx : Function.update x ⟨0, hn⟩ (!(x ⟨0, hn⟩)) =
      vecXor x (fun i => decide (i.val = 0)) := by
    funext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; cases hx0 : x ⟨0, hn⟩ <;> simp [vecXor, hx0]
    · have hv : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      simp [Function.update, hi, vecXor, hv]
  rw [hx, vecParity_xor]
  suffices h : vecParity (fun i : Fin n => decide (i.val = 0)) = true by
    rw [h]; cases vecParity x <;> rfl
  dsimp only [vecParity]
  cases hn_eq : n with
  | zero => omega
  | succ m =>
      simp only [List.finRange_succ, List.foldl_cons, Fin.val_zero, decide_true, Bool.false_xor]
      have htail : ∀ (l : List (Fin m)) (b : Bool),
          (l.map Fin.succ).foldl (fun acc (i : Fin (m + 1)) => xor acc (decide (i.val = 0))) b = b := by
        intro l
        induction l with
        | nil => intro b; rfl
        | cons a rest ih =>
            intro b
            simp only [List.map_cons, List.foldl_cons, Fin.val_succ, Nat.succ_ne_zero,
              decide_false, Bool.xor_false]
            exact ih b
      exact htail (List.finRange m) true

/-- Set of even-parity assignments `X = { x | par(x) = 0 }`. -/
def parityZeroSet (n : Nat) : Finset (Assignment n) :=
  Finset.univ.filter fun x => !vecParity x

/-- Set of odd-parity assignments `Y = { y | par(y) = 1 }`. -/
def parityOneSet (n : Nat) : Finset (Assignment n) :=
  Finset.univ.filter fun y => vecParity y

/-- Exact cardinality `|X| = |Y| = 2^(n - 1)` for `n ≥ 1`. -/
theorem card_paritySets {n : Nat} (hn : 0 < n) :
    (parityZeroSet n).card = 2 ^ (n - 1) ∧ (parityOneSet n).card = 2 ^ (n - 1) := by
  let flip : Assignment n → Assignment n := fun x => Function.update x ⟨0, hn⟩ (!(x ⟨0, hn⟩))
  have hflip_inv : Function.Involutive flip := by
    intro x; funext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; simp [flip]
    · simp [flip, hi]
  have hbij : (parityZeroSet n).card = (parityOneSet n).card := by
    refine Finset.card_bij (fun x _ => flip x) ?_ ?_ ?_
    · intro x hx
      simp only [parityZeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hx
      simp only [parityOneSet, Finset.mem_filter, Finset.mem_univ, true_and, flip]
      rw [vecParity_flipZero hn x, hx]; rfl
    · intro x₁ _ x₂ _ heq
      have := congrArg flip heq
      simpa [hflip_inv x₁, hflip_inv x₂] using this
    · intro y hy
      refine ⟨flip y, ?_, hflip_inv y⟩
      simp only [parityOneSet, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      simp only [parityZeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true', flip]
      rw [vecParity_flipZero hn y, hy]; rfl
  have hdisj : Disjoint (parityZeroSet n) (parityOneSet n) := by
    rw [Finset.disjoint_left]
    intro x hx0 hx1
    simp only [parityZeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hx0
    simp only [parityOneSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1
    rw [hx0] at hx1; cases hx1
  have hunion : parityZeroSet n ∪ parityOneSet n = Finset.univ := by
    ext x
    simp only [Finset.mem_union, parityZeroSet, parityOneSet, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    cases vecParity x <;> simp
  have hsum : (parityZeroSet n).card + (parityOneSet n).card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  have hpow : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
    cases n with
    | zero => omega
    | succ m => rw [Nat.succ_sub_one, Nat.pow_succ]; omega
  omega

/-- The Karchmer–Wigderson relation `KW_par(x, y) = { z : Fin n | x_z ≠ y_z }` for `n`-bit parity
(`par(x) = false`, `par(y) = true`). -/
def kwParRel (n : Nat) (x y : Assignment n) (z : Fin n) : Prop :=
  vecParity x = false ∧ vecParity y = true ∧ x z ≠ y z

/-- Non-vacuous implication form of `KW_par(x, y)` over unconstrained `(x, y) : Assignment n ×
Assignment n` (`par(x) = false → par(y) = true → x_z ≠ y_z`). -/
def kwParGame (n : Nat) (x y : Assignment n) (z : Fin n) : Prop :=
  vecParity x = false → vecParity y = true → x z ≠ y z

private theorem f2Dot_eq_true_iff_dotProduct {n : Nat} (u v : Assignment n) :
    f2Dot u v = true ↔ dotProduct (vecZMod u) (vecZMod v) = (1 : ZMod 2) := by
  dsimp only [f2Dot]
  simp

private theorem exists_linIndep_subset {n : Nat} (Y : Finset (Assignment n))
    (k : Nat) (hk : 2 ^ (k - 1) < Y.card) (hkpos : 0 < k) :
    ∃ bs : List (Fin n → ZMod 2),
      bs.length = k ∧ bs.Nodup ∧ (∀ b ∈ bs, zmodToVec b ∈ Y) ∧
        LinearIndependent (ZMod 2) (fun i : Fin bs.length => bs[i]) := by
  classical
  induction k with
  | zero => omega
  | succ m ih =>
      by_cases hm : m = 0
      · subst hm
        have hgt1 : 1 < Y.card := by simpa using hk
        have hex_nz : ∃ y₀ ∈ Y, vecZMod y₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          have hsub : Y ⊆ {vecZero n} := by
            intro u hu
            rw [Finset.mem_singleton]
            apply vecZMod_injective
            rw [PNP.XORCommFourierSparsityCore.vecZMod_zero]
            exact hall u hu
          have hcard := Finset.card_le_card hsub
          simp only [Finset.card_singleton] at hcard
          omega
        obtain ⟨y₀, hy₀, hnz0⟩ := hex_nz
        refine ⟨[vecZMod y₀], rfl, List.nodup_singleton _, fun b hb => ?_, ?_⟩
        · rw [List.mem_singleton.mp hb]; simp [hy₀]
        · simpa [linearIndependent_unique_iff] using hnz0
      · have hmpos : 0 < m := Nat.pos_of_ne_zero hm
        have hkm1 : 2 ^ (m - 1) < Y.card :=
          lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) (by omega)) hk
        obtain ⟨bs, hlen, hnodup, hmem, hli⟩ := ih hkm1 hmpos
        let S : LinearSubspace n := Submodule.span (ZMod 2) bs.toFinset
        have hdim_le : subspaceDim S ≤ bs.length := by
          dsimp only [subspaceDim, S]
          have hcard_span : Module.finrank (ZMod 2)
              (Submodule.span (ZMod 2) (bs.toFinset : Set (Fin n → ZMod 2))) ≤ bs.toFinset.card := by
            refine le_trans (finrank_span_le_card (bs.toFinset : Set (Fin n → ZMod 2))) ?_
            refine le_of_eq ?_
            congr 1
            ext v
            simp
          exact le_trans hcard_span (List.toFinset_card_le bs)
        have hcard_S : Fintype.card S ≤ 2 ^ m := by
          rw [card_linearSubspace S]
          exact Nat.pow_le_pow_right (by omega) (by omega)
        have hcard_sub : (Y.filter (fun y => vecZMod y ∉ (S : Set (Fin n → ZMod 2)))).Nonempty := by
          by_contra hempty
          rw [Finset.not_nonempty_iff_eq_empty] at hempty
          have hempty' : ∀ y ∈ Y, vecZMod y ∈ (S : Set (Fin n → ZMod 2)) := by
            intro y hy
            by_contra hns
            have hmemf : y ∈ Y.filter (fun u => vecZMod u ∉ (S : Set (Fin n → ZMod 2))) :=
              Finset.mem_filter.mpr ⟨hy, hns⟩
            rw [hempty] at hmemf
            exact Finset.notMem_empty y hmemf
          let Sfin : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun v => v ∈ (S : Set (Fin n → ZMod 2)))
          have hsub : Y.image vecZMod ⊆ Sfin := by
            intro v hv
            rw [Finset.mem_image] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, hempty' y hy⟩
          have hcard_img := Finset.card_le_card hsub
          have hSfin : Sfin.card = Fintype.card S := by
            dsimp only [Sfin]
            convert (Fintype.card_subtype (fun v : Fin n → ZMod 2 => v ∈ S)).symm
          rw [Finset.card_image_of_injective Y (@vecZMod_injective n), hSfin] at hcard_img
          have hk_eq : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
          rw [hk_eq] at hk
          have hYle : Y.card ≤ 2 ^ m := le_trans hcard_img hcard_S
          omega
        obtain ⟨y_new, hy_new⟩ := hcard_sub
        rw [Finset.mem_filter] at hy_new
        have hyY : y_new ∈ Y := hy_new.1
        have hy_nmem : vecZMod y_new ∉ S := by simpa using hy_new.2
        have hb_nmem : vecZMod y_new ∉ bs := fun hmem_bs =>
          hy_nmem (Submodule.subset_span (List.mem_toFinset.mpr hmem_bs))
        let bs' := vecZMod y_new :: bs
        refine ⟨bs', by simp [bs', hlen], List.nodup_cons.mpr ⟨hb_nmem, hnodup⟩, ?_, ?_⟩
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · simp [hyY]
          · exact hmem b hb'
        · have hmap : (fun i : Fin bs'.length => bs'[i]) =
              Fin.cons (vecZMod y_new) (fun i : Fin bs.length => bs[i]) := by
            funext i
            refine Fin.cases rfl (fun _ => rfl) i
          rw [hmap]
          refine linearIndependent_finCons.mpr ⟨hli, ?_⟩
          intro hspan
          apply hy_nmem
          have hrange : Set.range (fun i : Fin bs.length => bs[i]) =
              (bs.toFinset : Set (Fin n → ZMod 2)) := by
            ext v
            simp only [Set.mem_range, Finset.mem_coe, List.mem_toFinset]
            constructor
            · rintro ⟨i, rfl⟩; exact List.getElem_mem _
            · intro hv; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv; exact ⟨⟨i, hi⟩, rfl⟩
          have hsub_span : Submodule.span (ZMod 2) (Set.range fun i : Fin bs.length => bs[i]) = S := by
            dsimp only [S]
            rw [hrange]
          rw [hsub_span] at hspan
          exact hspan

/-- **`Claim 3.1`, Part 1 (`BEGY '19`):** If `Y ⊆ {0, 1}^n` has cardinality
`|Y| ≥ 2^(n / 2) + n / 2 + 2`, then there exist two distinct elements `y₁, y₂ ∈ Y` with
`⟨y₁, y₂⟩ = 1` over `GF(2)`. -/
theorem claim_3_1_dot_one {n : Nat} (Y : Finset (Assignment n))
    (hcard : 2 ^ (n / 2) + n / 2 + 2 ≤ Y.card) :
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ ≠ y₂ ∧ f2Dot y₁ y₂ = true := by
  classical
  let k := n / 2 + 1
  have hk_pow : 2 ^ (k - 1) < Y.card := by
    have : k - 1 = n / 2 := Nat.add_sub_cancel _ 1
    rw [this]; omega
  obtain ⟨bs, hlen, _, hmem, hli⟩ := exists_linIndep_subset Y k hk_pow (Nat.succ_pos _)
  let L : LinearSubspace n := Submodule.span (ZMod 2) bs.toFinset
  have hrange : Set.range (fun i : Fin bs.length => bs[i]) = (bs.toFinset : Set (Fin n → ZMod 2)) := by
    ext v
    simp only [Set.mem_range, Finset.mem_coe, List.mem_toFinset]
    constructor
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _
    · intro hv; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv; exact ⟨⟨i, hi⟩, rfl⟩
  have hdim_L : subspaceDim L = k := by
    dsimp only [subspaceDim, L]
    rw [← hrange, finrank_span_eq_card hli, Fintype.card_fin, hlen]
  have hdim_perp : subspaceDim (orthComp L) ≤ n / 2 := by
    have hsum := subspaceDim_add_orthComp L
    rw [hdim_L] at hsum
    dsimp only [k] at hsum
    omega
  have hcard_perp : Fintype.card (orthComp L) ≤ 2 ^ (n / 2) := by
    rw [card_linearSubspace (orthComp L)]
    exact Nat.pow_le_pow_right (by omega) hdim_perp
  let Y' := Y.filter (fun y => vecZMod y ∉ bs)
  have hY'_card : 2 ^ (n / 2) + 1 ≤ Y'.card := by
    have hsub : Y \ (bs.toFinset.image zmodToVec) ⊆ Y' := by
      intro y hy
      rw [Finset.mem_sdiff, Finset.mem_image] at hy
      rw [Finset.mem_filter]
      refine ⟨hy.1, fun hmem_bs => hy.2 ⟨vecZMod y, List.mem_toFinset.mpr hmem_bs, ?_⟩⟩
      exact (vecZModEquiv n).left_inv y
    have hle := Finset.card_le_card hsub
    have hsdiff : Y.card ≤ (Y \ (bs.toFinset.image zmodToVec)).card + (bs.toFinset.image zmodToVec).card := by
      have hunion : Y ⊆ (Y \ (bs.toFinset.image zmodToVec)) ∪ (bs.toFinset.image zmodToVec) := by
        intro u hu
        by_cases hm : u ∈ bs.toFinset.image zmodToVec
        · exact Finset.mem_union_right _ hm
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hu, hm⟩)
      exact le_trans (Finset.card_le_card hunion) (Finset.card_union_le _ _)
    have himg : (bs.toFinset.image zmodToVec).card ≤ k :=
      le_trans Finset.card_image_le (by simpa [hlen] using List.toFinset_card_le bs)
    omega
  have hex : ∃ y₂ ∈ Y', vecZMod y₂ ∉ (orthComp L : Set (Fin n → ZMod 2)) := by
    by_contra hall
    push Not at hall
    let Pfin : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun v => v ∈ (orthComp L : Set (Fin n → ZMod 2)))
    have hsub : Y'.image vecZMod ⊆ Pfin := by
      intro v hv
      rw [Finset.mem_image] at hv
      obtain ⟨y, hy, rfl⟩ := hv
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hall y hy⟩
    have hcard_img := Finset.card_le_card hsub
    have hPfin : Pfin.card = Fintype.card (orthComp L) := by
      dsimp only [Pfin]
      convert (Fintype.card_subtype (fun v : Fin n → ZMod 2 => v ∈ orthComp L)).symm
    rw [Finset.card_image_of_injective Y' (@vecZMod_injective n), hPfin] at hcard_img
    omega
  obtain ⟨y₂, hy₂', hy₂_nperp⟩ := hex
  rw [Finset.mem_filter] at hy₂'
  have hy₂Y : y₂ ∈ Y := hy₂'.1
  have hy₂_nbs : vecZMod y₂ ∉ bs := hy₂'.2
  have hex_b : ∃ b ∈ bs, dotProduct (vecZMod y₂) b ≠ 0 := by
    by_contra hzero
    push Not at hzero
    apply hy₂_nperp
    simp only [SetLike.mem_coe, mem_orthComp]
    intro v hv
    have hv_span : v ∈ Submodule.span (ZMod 2) (bs.toFinset : Set (Fin n → ZMod 2)) := hv
    refine Submodule.span_induction (p := fun u _ => dotProduct (vecZMod y₂) u = 0)
      (fun u hu => hzero u (List.mem_toFinset.mp hu)) (by simp)
      (fun u₁ u₂ _ _ h1 h2 => by rw [dotProduct_add, h1, h2, add_zero])
      (fun c u _ hu => by rw [dotProduct_smul, hu, smul_zero]) hv_span
  obtain ⟨b, hb_bs, hb_nz⟩ := hex_b
  let y₁ := zmodToVec b
  have hy₁Y : y₁ ∈ Y := hmem b hb_bs
  have hne : y₁ ≠ y₂ := by
    intro heq
    apply hy₂_nbs
    have : vecZMod y₁ = b := (vecZModEquiv n).right_inv b
    rw [← heq, this]
    exact hb_bs
  have hdot1 : dotProduct (vecZMod y₁) (vecZMod y₂) = (1 : ZMod 2) := by
    rw [dotProduct_comm]
    have heqb : vecZMod y₁ = b := (vecZModEquiv n).right_inv b
    rw [heqb]
    set s := dotProduct (vecZMod y₂) b
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) s with hs0 | hs1
    · exact absurd hs0 hb_nz
    · exact hs1
  exact ⟨y₁, hy₁Y, y₂, hy₂Y, hne, (f2Dot_eq_true_iff_dotProduct y₁ y₂).mpr hdot1⟩

/-- **`Claim 3.1`, Part 2 (`BEGY '19`):** If `Y ⊆ {0, 1}^n` has cardinality
`|Y| ≥ 2^((n + 1) / 2) + (n + 1) / 2 + 2`, then there exist two distinct elements `y₁, y₂ ∈ Y`
with `⟨y₁, y₂⟩ = 0` over `GF(2)` (via embedding `y ↦ (y, 1)` into `{0, 1}^{n + 1}`). -/
theorem claim_3_1_dot_zero {n : Nat} (Y : Finset (Assignment n))
    (hcard : 2 ^ ((n + 1) / 2) + (n + 1) / 2 + 2 ≤ Y.card) :
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ ≠ y₂ ∧ f2Dot y₁ y₂ = false := by
  let lift : Assignment n → Assignment (n + 1) := fun y => Fin.snoc y true
  have hlift_inj : Function.Injective lift := by
    intro y₁ y₂ h
    funext i
    have := congrFun h i.castSucc
    simpa [lift, Fin.snoc_castSucc] using this
  let Yt : Finset (Assignment (n + 1)) := Y.image lift
  have hYt_card : 2 ^ ((n + 1) / 2) + (n + 1) / 2 + 2 ≤ Yt.card := by
    rw [Finset.card_image_of_injective Y hlift_inj]
    exact hcard
  obtain ⟨z₁, hz₁, z₂, hz₂, hne, hdot⟩ := claim_3_1_dot_one Yt hYt_card
  rw [Finset.mem_image] at hz₁ hz₂
  obtain ⟨y₁, hy₁, rfl⟩ := hz₁
  obtain ⟨y₂, hy₂, rfl⟩ := hz₂
  have hy_ne : y₁ ≠ y₂ := fun h => hne (congrArg lift h)
  have hdot0 : f2Dot y₁ y₂ = false := by
    have := f2Dot_snoc_true y₁ y₂
    change f2Dot (lift y₁) (lift y₂) = !(f2Dot y₁ y₂) at this
    rw [hdot] at this
    cases h0 : f2Dot y₁ y₂ <;> simp [h0] at this ⊢
  exact ⟨y₁, hy₁, y₂, hy₂, hy_ne, hdot0⟩

/-- Exact combined `Claim 3.1` threshold matching `vecParity (fun i => !(x i))` for both parities:
`|Y| ≥ 2^(n / 2) + n / 2 + 2` suffices to find `y₁ ≠ y₂ ∈ Y` with `⟨y₁, y₂⟩ = par(x̄)` whenever
`vecParity x = false`. -/
theorem claim_3_1_for_parity {n : Nat} (x : Assignment n) (hx : vecParity x = false)
    (Y : Finset (Assignment n)) (hcard : 2 ^ (n / 2) + n / 2 + 2 ≤ Y.card) :
    ∃ y₁ ∈ Y, ∃ y₂ ∈ Y, y₁ ≠ y₂ ∧
      f2Dot y₁ y₂ = vecParity (fun i => !(x i)) := by
  rw [vecParity_not x, hx, Bool.false_xor]
  by_cases hodd : n % 2 = 1
  · simp only [hodd, decide_true]
    exact claim_3_1_dot_one Y hcard
  · have hev : n % 2 = 0 := by omega
    have hdiv : (n + 1) / 2 = n / 2 := by omega
    simp only [hodd, decide_false]
    apply claim_3_1_dot_zero Y
    rw [hdiv]
    exact hcard

/-! ## Section 3: Repaired `Claim 3.3` (`[BEGY-E6]`) & Explicit Counterexample -/

/-- Repaired `Claim 3.3` assignment `x'` (`[BEGY-E6]`): `x'_i = y_i` when `y_i = y'_i`, and
`x'_i = !x_i` when `y_i ≠ y'_i` (fixing the erroneous `x'_i = x_i` branch). -/
def makeConfusedX' {n : Nat} (x y y' : Assignment n) : Assignment n :=
  fun i => if y i == y' i then y i else !(x i)

/-- Published buggy `Claim 3.3` assignment (`x'_i = x_i` when `y_i ≠ y'_i`), shown false by
`begy_e6_counterexample`. -/
def buggyConfusedX' {n : Nat} (x y y' : Assignment n) : Assignment n :=
  fun i => if y i == y' i then y i else x i

/-- Algebraic equivalence `makeConfusedX' x y y' i = ((!x_i ⊕ y_i) && (!x_i ⊕ y'_i)) ⊕ !x_i` used
in the parity calculation of `Claim 3.3`. -/
theorem makeConfusedX'_eq_poly {n : Nat} (x y y' : Assignment n) (i : Fin n) :
    makeConfusedX' x y y' i =
      xor (xor (!(x i)) (y i) && xor (!(x i)) (y' i)) (!(x i)) := by
  dsimp only [makeConfusedX']
  cases x i <;> cases y i <;> cases y' i <;> decide

private theorem vecParity_and_eq_f2Dot {n : Nat} (u v : Assignment n) :
    vecParity (fun i => u i && v i) = f2Dot u v := by
  dsimp only [vecParity, f2Dot]
  have hl : ∀ (l : List (Fin n)) (hl : l.Nodup),
      (l.foldl (fun acc i => xor acc (u i && v i)) false) =
        decide (∑ i ∈ l.toFinset, (if (u i && v i) = true then (1 : ZMod 2) else 0) = 1) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a rest ih =>
        obtain ⟨ha, hrest⟩ := List.nodup_cons.mp hl
        simp only [List.foldl_cons, Bool.false_xor]
        rw [foldl_xor_init rest (fun i => u i && v i) (u a && v a)]
        rw [ih hrest]
        rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr ha)]
        set s : ZMod 2 := ∑ i ∈ rest.toFinset, if (u i && v i) = true then (1 : ZMod 2) else 0
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) s with hs | hs <;>
          cases u a && v a <;> simp [hs]
  have hfin := hl (List.finRange n) (List.nodup_finRange n)
  have huniv : (List.finRange n).toFinset = Finset.univ := by ext i; simp
  rw [huniv] at hfin
  have hsum : (∑ i : Fin n, if (u i && v i) = true then (1 : ZMod 2) else 0) =
      dotProduct (vecZMod u) (vecZMod v) := by
    dsimp only [dotProduct, vecZMod]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases hu : u i <;> cases hv : v i <;> simp
  rw [hsum] at hfin
  exact hfin

/-- **`Claim 3.3` (Repaired `[BEGY-E6]`):** Given `x ∈ X`, `y, y' ∈ Y` with `y ≠ y'` and
`⟨x̄ ⊕ y, x̄ ⊕ y'⟩ = par(x̄)`, `x' = makeConfusedX' x y y'` satisfies:
1. `vecParity x' = false` (`x' ∈ X`),
2. `x' ≠ x`,
3. `kwParRel n x' y ∩ kwParRel n x' y' = ∅`,
4. `kwParRel n x' y ∩ kwParRel n x y = ∅` and `kwParRel n x' y' ∩ kwParRel n x y' = ∅`. -/
theorem claim_3_3_repaired {n : Nat} (x y y' : Assignment n)
    (_hx : vecParity x = false) (_hy : vecParity y = true) (_hy' : vecParity y' = true)
    (hyne : y ≠ y')
    (hdot : f2Dot (vecXor (fun i => !(x i)) y) (vecXor (fun i => !(x i)) y') =
      vecParity (fun i => !(x i))) :
    let x' := makeConfusedX' x y y'
    vecParity x' = false ∧
    x' ≠ x ∧
    (∀ i : Fin n, ¬(kwParRel n x' y i ∧ kwParRel n x' y' i)) ∧
    (∀ i : Fin n, ¬(kwParRel n x' y i ∧ kwParRel n x y i)) ∧
    (∀ i : Fin n, ¬(kwParRel n x' y' i ∧ kwParRel n x y' i)) := by
  intro x'
  have hx'_par : vecParity x' = false := by
    have heq : x' = vecXor (fun i => xor (!(x i)) (y i) && xor (!(x i)) (y' i))
        (fun i => !(x i)) := by
      funext i; exact makeConfusedX'_eq_poly x y y' i
    rw [heq, vecParity_xor]
    have hprod : vecParity (fun i => xor (!(x i)) (y i) && xor (!(x i)) (y' i)) =
        f2Dot (vecXor (fun i => !(x i)) y) (vecXor (fun i => !(x i)) y') :=
      vecParity_and_eq_f2Dot (vecXor (fun i => !(x i)) y) (vecXor (fun i => !(x i)) y')
    rw [hprod, hdot]
    cases vecParity (fun i => !(x i)) <;> rfl
  have hx'_ne : x' ≠ x := by
    intro heq
    apply hyne
    funext i
    have h1 := congrFun heq i
    dsimp only [x', makeConfusedX'] at h1
    by_cases hye : y i = y' i
    · exact hye
    · have hbeq : (y i == y' i) = false := beq_false_of_ne hye
      rw [hbeq] at h1
      cases hx_i : x i <;> simp [hx_i] at h1
  refine ⟨hx'_par, hx'_ne, ?_, ?_, ?_⟩
  · intro i ⟨h1, h2⟩
    dsimp only [kwParRel, x', makeConfusedX'] at h1 h2 h2
    by_cases hye : y i = y' i
    · have hbeq : (y i == y' i) = true := beq_iff_eq.mpr hye
      simp only [hbeq, ↓reduceIte] at h1
      exact h1.2.2 rfl
    · have hbeq : (y i == y' i) = false := beq_false_of_ne hye
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1 h2
      cases hx_i : x i <;> cases hy_i : y i <;> cases hy'_i : y' i <;>
        simp [hx_i, hy_i, hy'_i] at h1 h2 hye
  · intro i ⟨h1, h2⟩
    dsimp only [kwParRel, x', makeConfusedX'] at h1 h2 h2
    by_cases hye : y i = y' i
    · have hbeq : (y i == y' i) = true := beq_iff_eq.mpr hye
      simp only [hbeq, ↓reduceIte] at h1
      exact h1.2.2 rfl
    · have hbeq : (y i == y' i) = false := beq_false_of_ne hye
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1
      cases hx_i : x i <;> cases hy_i : y i <;> simp [hx_i, hy_i] at h1 h2
  · intro i ⟨h1, h2⟩
    dsimp only [kwParRel, x', makeConfusedX'] at h1 h2
    by_cases hye : y i = y' i
    · have hbeq : (y i == y' i) = true := beq_iff_eq.mpr hye
      simp only [hbeq, ↓reduceIte] at h1
      exact h1.2.2 hye
    · have hbeq : (y i == y' i) = false := beq_false_of_ne hye
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at h1
      cases hx_i : x i <;> cases hy'_i : y' i <;> simp [hx_i, hy'_i] at h1 h2

/-- Concrete `[BEGY-E6]` counterexample `x = 0000`. -/
def begyE6_x : Assignment 4 := fun _ => false
/-- Counterexample `y = 1100` for `[BEGY-E6]`. -/
def begyE6_y : Assignment 4 := fun i => decide (i.val < 2)
/-- Counterexample `y' = 0011` for `[BEGY-E6]`. -/
def begyE6_y' : Assignment 4 := fun i => decide (2 ≤ i.val)

/-- **`[BEGY-E6]` Counterexample (`decide`):** Under the published buggy `x'_i = x_i` branch
(`buggyConfusedX'`), `x = 0000, y = 1100, y' = 0011` yields `buggyConfusedX' x y y' = x`, so
coordinates `0` and `1` simultaneously satisfy `x'_i ≠ y_i` and `x_i ≠ y_i` (while repaired
`makeConfusedX'` outputs `1111` and makes `{i | x'_i ≠ y_i} ∩ {i | x_i ≠ y_i} = ∅`). -/
theorem begy_e6_counterexample :
    buggyConfusedX' begyE6_x begyE6_y begyE6_y' = begyE6_x ∧
    (buggyConfusedX' begyE6_x begyE6_y begyE6_y' 0 ≠ begyE6_y 0 ∧ begyE6_x 0 ≠ begyE6_y 0) ∧
    (∀ i : Fin 4, ¬(makeConfusedX' begyE6_x begyE6_y begyE6_y' i ≠ begyE6_y i ∧
        begyE6_x i ≠ begyE6_y i)) ∧
    (∀ i : Fin 4, ¬(makeConfusedX' begyE6_x begyE6_y begyE6_y' i ≠ begyE6_y' i ∧
        begyE6_x i ≠ begyE6_y' i)) := by
  decide

/-! ## Section 4: Repaired `Lemma 3.2` (`[BEGY-E3]`) & `Theorem 3.4` (`1/5` `KW_par` Impossibility) -/

/-- Exact `Claim 3.1` threshold `Υ_exact(n) = 2^(n / 2) + n / 2 + 2`. -/
def upsilonExact (n : Nat) : Nat :=
  2 ^ (n / 2) + n / 2 + 2

/-- Upper-half `Claim 3.1` threshold `Υ_upper(n) = 2^((n + 1) / 2) + n / 2 + 2`. -/
def upsilonUpper (n : Nat) : Nat :=
  2 ^ ((n + 1) / 2) + n / 2 + 2

/-- Concrete `[BEGY-E3]` `n = 9` counterexample (`decide`): under `2^(n-1)` RHS, `n = 9` has
`Υ_upper(9) * 7 = 38 * 7 = 266 > 256 = 2^(9 - 1)` (while `n = 10` gives `39 * 10 = 390 ≤ 512`). -/
theorem begy_e3_n9_cube_counterexample :
    7 ^ 3 < 2 ^ 9 ∧ upsilonUpper 9 * 7 = 266 ∧ 2 ^ (9 - 1) = 256 ∧ 256 < 266 ∧
    10 ^ 3 < 2 ^ 10 ∧ upsilonUpper 10 * 10 = 390 ∧ 390 ≤ 2 ^ (10 - 1) := by
  decide

/-- Concrete `[BEGY-E3]` `n = 12` averaging counterexample (`decide`): accounting for `|Y| = 2^(n-1)`
so averaging over `X × Y` yields `|Y'| ≥ 2^(n-2)`, `n = 12` gives `72 * 15 = 1080 > 1024 = 2^10`
(while `n = 13` gives `72 * 20 = 1440 ≤ 2048 = 2^11`). -/
theorem begy_e3_n12_averaging_counterexample :
    15 ^ 3 < 2 ^ 12 ∧ upsilonExact 12 * 15 = 1080 ∧ 2 ^ (12 - 2) = 1024 ∧ 1024 < 1080 ∧
    20 ^ 3 < 2 ^ 13 ∧ upsilonExact 13 * 20 = 1440 ∧ 1440 ≤ 2 ^ (13 - 2) := by
  decide

private theorem eight_mul_half_add_two_le_pow {n : Nat} (hn : 14 ≤ n) :
    8 * (n / 2 + 2) ≤ 2 ^ (n / 2) := by
  induction n using Nat.strongRecOn with
  | ind k ih =>
      by_cases hk16 : k < 16
      · interval_cases k <;> decide
      · have hk2 : 14 ≤ k - 2 := by omega
        have hsub := ih (k - 2) (by omega) hk2
        have hdiv : k / 2 = (k - 2) / 2 + 1 := by omega
        rw [hdiv, Nat.pow_succ]
        omega

private theorem le_of_pow_three_le {a b : Nat} (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hlt
  have hba : b < a := Nat.lt_of_not_le hlt
  have hb3 : b ^ 3 < a ^ 3 := Nat.pow_lt_pow_left hba (by decide)
  omega

/-- General `n ≥ 10` cube-threshold arithmetic lemma (`[BEGY-E3]`): for all `n ≥ 10` and `m` with
`m^3 < 2^n`, `upsilonUpper n * m ≤ 2^(n - 1)`. -/
theorem begy_e3_n10_cube_threshold {n m : Nat} (hn : 10 ≤ n) (hm : m ^ 3 < 2 ^ n) :
    upsilonUpper n * m ≤ 2 ^ (n - 1) := by
  by_cases hsmall : n < 16
  · have hm_bound : ∀ k : Nat, (k + 1) ^ 3 ≥ 2 ^ n → m ≤ k := by
      intro k hk
      by_contra hgt
      have h1 : (k + 1) ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
      omega
    interval_cases n
    · have := hm_bound 10 (by decide); exact Nat.le_trans (Nat.mul_le_mul_left _ this) (by decide)
    · have := hm_bound 12 (by decide); exact Nat.le_trans (Nat.mul_le_mul_left _ this) (by decide)
    · have := hm_bound 15 (by decide); exact Nat.le_trans (Nat.mul_le_mul_left _ this) (by decide)
    · have := hm_bound 20 (by decide); exact Nat.le_trans (Nat.mul_le_mul_left _ this) (by decide)
    · have := hm_bound 25 (by decide); exact Nat.le_trans (Nat.mul_le_mul_left _ this) (by decide)
    · have := hm_bound 31 (by decide); exact Nat.le_trans (Nat.mul_le_mul_left _ this) (by decide)
  · have hn16 : 16 ≤ n := by omega
    have hlin := eight_mul_half_add_two_le_pow (by omega : 14 ≤ n)
    have hpow_half : 2 ^ (n / 2) ≤ 2 ^ ((n + 1) / 2) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h8u : 8 * upsilonUpper n ≤ 9 * 2 ^ ((n + 1) / 2) := by
      dsimp only [upsilonUpper]
      omega
    have hexp : 3 * ((n + 1) / 2) + n + 10 ≤ 3 * (n - 1) + 9 := by omega
    have hcube : (8 * upsilonUpper n * m) ^ 3 ≤ (8 * 2 ^ (n - 1)) ^ 3 := by
      calc (8 * upsilonUpper n * m) ^ 3
          = (8 * upsilonUpper n) ^ 3 * m ^ 3 := Nat.mul_pow _ _ 3
        _ ≤ (9 * 2 ^ ((n + 1) / 2)) ^ 3 * 2 ^ n :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h8u 3) (Nat.le_of_lt hm)
        _ = 9 ^ 3 * (2 ^ ((n + 1) / 2)) ^ 3 * 2 ^ n := by rw [Nat.mul_pow]
        _ = 9 ^ 3 * (2 ^ (3 * ((n + 1) / 2)) * 2 ^ n) := by
            rw [← Nat.pow_mul, mul_comm ((n + 1) / 2) 3, mul_assoc]
        _ ≤ 2 ^ 10 * 2 ^ (3 * ((n + 1) / 2) + n) := by
            rw [Nat.pow_add]
            exact Nat.mul_le_mul_right _ (by decide : 9 ^ 3 ≤ 2 ^ 10)
        _ = 2 ^ (3 * ((n + 1) / 2) + n + 10) := by
            rw [← Nat.pow_add, add_comm 10]
        _ ≤ 2 ^ (3 * (n - 1) + 9) := Nat.pow_le_pow_right (by omega) hexp
        _ = 8 ^ 3 * (2 ^ (n - 1)) ^ 3 := by
            have : (8 : Nat) ^ 3 = 2 ^ 9 := by decide
            rw [this, Nat.pow_add, ← Nat.pow_mul, mul_comm (n - 1) 3, mul_comm (2 ^ 9)]
        _ = (8 * 2 ^ (n - 1)) ^ 3 := (Nat.mul_pow 8 _ 3).symm
    have h8 : 8 * (upsilonUpper n * m) ≤ 8 * 2 ^ (n - 1) := by
      have htmp := le_of_pow_three_le hcube
      rw [mul_assoc] at htmp
      exact htmp
    omega

/-- General `n ≥ 13` averaging-threshold arithmetic lemma (`[BEGY-E3]`): for all `n ≥ 13` and `m`
with `m^3 < 2^n`, `upsilonExact n * m ≤ 2^(n - 2)`. -/
theorem begy_e3_n13_averaging_threshold {n m : Nat} (hn : 13 ≤ n) (hm : m ^ 3 < 2 ^ n) :
    upsilonExact n * m ≤ 2 ^ (n - 2) := by
  by_cases h13 : n = 13
  · subst h13
    have hm20 : m ≤ 20 := by
      by_contra hgt
      have h1 : 21 ^ 3 ≤ m ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2 : 21 ^ 3 = 9261 := by decide
      have h3 : 2 ^ 13 = 8192 := by decide
      omega
    exact Nat.le_trans (Nat.mul_le_mul_left _ hm20) (by decide)
  · have hn14 : 14 ≤ n := by omega
    have hlin := eight_mul_half_add_two_le_pow hn14
    have h8u : 8 * upsilonExact n ≤ 9 * 2 ^ (n / 2) := by
      dsimp only [upsilonExact]
      omega
    have hexp : 3 * (n / 2) + n + 10 ≤ 3 * (n - 2) + 9 := by omega
    have hcube : (8 * upsilonExact n * m) ^ 3 ≤ (8 * 2 ^ (n - 2)) ^ 3 := by
      calc (8 * upsilonExact n * m) ^ 3
          = (8 * upsilonExact n) ^ 3 * m ^ 3 := Nat.mul_pow _ _ 3
        _ ≤ (9 * 2 ^ (n / 2)) ^ 3 * 2 ^ n :=
            Nat.mul_le_mul (Nat.pow_le_pow_left h8u 3) (Nat.le_of_lt hm)
        _ = 9 ^ 3 * (2 ^ (n / 2)) ^ 3 * 2 ^ n := by rw [Nat.mul_pow]
        _ = 9 ^ 3 * (2 ^ (3 * (n / 2)) * 2 ^ n) := by
            rw [← Nat.pow_mul, mul_comm (n / 2) 3, mul_assoc]
        _ ≤ 2 ^ 10 * 2 ^ (3 * (n / 2) + n) := by
            rw [Nat.pow_add]
            exact Nat.mul_le_mul_right _ (by decide : 9 ^ 3 ≤ 2 ^ 10)
        _ = 2 ^ (3 * (n / 2) + n + 10) := by
            rw [← Nat.pow_add, add_comm 10]
        _ ≤ 2 ^ (3 * (n - 2) + 9) := Nat.pow_le_pow_right (by omega) hexp
        _ = 8 ^ 3 * (2 ^ (n - 2)) ^ 3 := by
            have : (8 : Nat) ^ 3 = 2 ^ 9 := by decide
            rw [this, Nat.pow_add, ← Nat.pow_mul, mul_comm (n - 2) 3, mul_comm (2 ^ 9)]
        _ = (8 * 2 ^ (n - 2)) ^ 3 := (Nat.mul_pow 8 _ 3).symm
    have h8 : 8 * (upsilonExact n * m) ≤ 8 * 2 ^ (n - 2) := by
      have htmp := le_of_pow_three_le hcube
      rw [mul_assoc] at htmp
      exact htmp
    omega

private def encTracePrefix {Sigma : Type} (k : Nat) (l : List Sigma) : Fin k → Option Sigma :=
  fun i => l[i.val]?

private theorem encTracePrefix_inj_on_le {Sigma : Type} :
    ∀ (k : Nat) (l₁ l₂ : List Sigma),
      l₁.length ≤ k → l₂.length ≤ k →
      encTracePrefix k l₁ = encTracePrefix k l₂ → l₁ = l₂ := by
  intro k l₁ l₂ h1 h2 heq
  induction k generalizing l₁ l₂ with
  | zero =>
      have : l₁ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h1)
      have : l₂ = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h2)
      subst_vars; rfl
  | succ k ih =>
      cases l₁ with
      | nil =>
          cases l₂ with
          | nil => rfl
          | cons b bs =>
              have h0 := congrFun heq ⟨0, Nat.succ_pos k⟩
              simp [encTracePrefix] at h0
      | cons a as =>
          cases l₂ with
          | nil =>
              have h0 := congrFun heq ⟨0, Nat.succ_pos k⟩
              simp [encTracePrefix] at h0
          | cons b bs =>
              have h0 := congrFun heq ⟨0, Nat.succ_pos k⟩
              simp only [encTracePrefix, List.getElem?_cons_zero, Option.some.injEq] at h0
              subst h0
              congr 1
              apply ih as bs (by simpa using h1) (by simpa using h2)
              funext i
              have hi := congrFun heq i.succ
              simpa [encTracePrefix] using hi

private theorem exists_majority_x_for_alice_sparse {n : Nat} (hn : 0 < n)
    (P : Assignment n → Assignment n → Bool)
    (hmaj : (Finset.univ.filter fun p : Assignment n × Assignment n =>
      p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧ P p.1 p.2 = true).card * 2 ≥
      (parityZeroSet n).card * (parityOneSet n).card) :
    ∃ x₀ ∈ parityZeroSet n,
      (parityOneSet n).card ≤ 2 * ((parityOneSet n).filter fun y => P x₀ y = true).card := by
  by_contra hnone
  push Not at hnone
  have hsum2 : 2 * ∑ x ∈ parityZeroSet n, ((parityOneSet n).filter fun y => P x y = true).card <
      (parityZeroSet n).card * (parityOneSet n).card := by
    have hlt_each : ∀ x ∈ parityZeroSet n,
        2 * ((parityOneSet n).filter fun y => P x y = true).card < (parityOneSet n).card :=
      fun x hx => hnone x hx
    have hle_sum : 2 * ∑ x ∈ parityZeroSet n, ((parityOneSet n).filter fun y => P x y = true).card +
        (parityZeroSet n).card ≤ (parityZeroSet n).card * (parityOneSet n).card := by
      have h1 : ∑ x ∈ parityZeroSet n, (2 * ((parityOneSet n).filter fun y => P x y = true).card + 1) ≤
          ∑ _x ∈ parityZeroSet n, (parityOneSet n).card :=
        Finset.sum_le_sum fun x hx => hlt_each x hx
      rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
        ← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at h1
      exact h1
    have hpos : 0 < (parityZeroSet n).card := by
      rw [(card_paritySets hn).1]; exact Nat.pow_pos (by decide)
    omega
  have hbij : (Finset.univ.filter fun p : Assignment n × Assignment n =>
      p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧ P p.1 p.2 = true).card =
      ∑ x ∈ parityZeroSet n, ((parityOneSet n).filter fun y => P x y = true).card := by
    rw [Finset.card_eq_sum_ones]
    have hprod : Finset.univ.filter (fun p : Assignment n × Assignment n =>
        p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧ P p.1 p.2 = true) =
        (parityZeroSet n).biUnion (fun x =>
          ((parityOneSet n).filter fun y => P x y = true).map
            ⟨fun y => (x, y), fun y₁ y₂ h => (Prod.ext_iff.mp h).2⟩) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hx, hy, hP⟩; exact ⟨x, hx, y, ⟨hy, hP⟩, rfl⟩
      · rintro ⟨x', hx', y', ⟨hy', hP⟩, heq⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq
        exact ⟨hx', hy', hP⟩
    rw [hprod, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.card_eq_sum_ones, Finset.card_map]
    · intro x₁ _ x₂ _ hne
      exact Finset.disjoint_left.mpr fun p hp₁ hp₂ => by
        simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp₁ hp₂
        obtain ⟨_, _, rfl⟩ := hp₁
        obtain ⟨_, _, heq⟩ := hp₂
        exact hne (Prod.ext_iff.mp heq).1.symm
  rw [hbij] at hmaj
  omega

/-- **`Lemma 3.2` (Alice-sparse side, Repaired `[BEGY-E3]`):** For `n ≥ 13`, any `b`, `k = 2 * b`,
and any `FeedbackProto` over finite `Sigma` with `((2 * |Sigma|)^k)^3 < 2^n`, if at least half
of `(x, y) ∈ X × Y` have Alice speaking `≤ b` times during the first `k` rounds of `π(none, x, y)`,
then there exist `x₀ ≠ x₁ ∈ X` and `y₀ ≠ y₁ ∈ Y` satisfying `(1), (2), (3)` of `Lemma 3.2`. -/
theorem lemma_3_2_alice {n b : Nat} {Sigma Out : Type} [Fintype Sigma] [DecidableEq Sigma]
    (hn : 13 ≤ n) (hsigma : 1 ≤ Fintype.card Sigma)
    (π : FeedbackProto (Assignment n) (Assignment n) Sigma Out)
    (hcube : ((2 * Fintype.card Sigma) ^ (2 * b)) ^ 3 < 2 ^ n)
    (hmaj : (Finset.univ.filter fun p : Assignment n × Assignment n =>
        p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
        (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).1 ≤ b).card * 2 ≥
      (parityZeroSet n).card * (parityOneSet n).card) :
    ∃ x₀ x₁ y₀ y₁ : Assignment n,
      vecParity x₀ = false ∧ vecParity x₁ = false ∧ vecParity y₀ = true ∧ vecParity y₁ = true ∧
      x₀ ≠ x₁ ∧ y₀ ≠ y₁ ∧
      (π.recvTrace (noNoise Sigma) x₀ y₀).take (2 * b) =
        (π.recvTrace (noNoise Sigma) x₀ y₁).take (2 * b) ∧
      (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) x₀ y₀).take (2 * b))).1 ≤ b ∧
      (∀ i : Fin n, ¬(kwParRel n x₁ y₀ i ∧ kwParRel n x₁ y₁ i)) ∧
      (∀ i : Fin n, ¬(kwParRel n x₁ y₀ i ∧ kwParRel n x₀ y₀ i)) := by
  let k := 2 * b
  have hnpos : 0 < n := by omega
  have hPeq : (Finset.univ.filter fun p : Assignment n × Assignment n =>
      p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
      decide ((π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) p.1 p.2).take k)).1 ≤ b) = true) =
      (Finset.univ.filter fun p : Assignment n × Assignment n =>
      p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
      (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).1 ≤ b) := by
    ext ⟨x, y⟩; simp [k]
  obtain ⟨x₀, hx₀, hY'_card2⟩ := exists_majority_x_for_alice_sparse hnpos
    (fun x y => decide ((π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) x y).take k)).1 ≤ b))
    (by rw [hPeq]; exact hmaj)
  have hx₀_par : vecParity x₀ = false := by
    simp only [parityZeroSet, Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true'] at hx₀
    exact hx₀
  let Y' := (parityOneSet n).filter fun y =>
    decide ((π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) x₀ y).take k)).1 ≤ b)
  have hY'_card : 2 ^ (n - 2) ≤ Y'.card := by
    have hcardY := (card_paritySets hnpos).2
    have hpow : 2 ^ (n - 1) = 2 * 2 ^ (n - 2) := by
      have : n - 1 = (n - 2) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have h2 : 2 * 2 ^ (n - 2) ≤ 2 * Y'.card := by
      simpa [Y', hcardY, hpow] using hY'_card2
    omega
  let fEnc : Assignment n → (Fin k → Option Sigma) :=
    fun y => encTracePrefix k ((π.recvTrace (noNoise Sigma) x₀ y).take k)
  let M := Fintype.card (Fin k → Option Sigma)
  have hM_eq : M = (Fintype.card Sigma + 1) ^ k := by
    dsimp only [M]
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
  have hM_le : M ≤ (2 * Fintype.card Sigma) ^ k := by
    rw [hM_eq]
    exact Nat.pow_le_pow_left (by omega) k
  have hM_cube : M ^ 3 < 2 ^ n := lt_of_le_of_lt (Nat.pow_le_pow_left hM_le 3) hcube
  have hthresh : upsilonExact n * M ≤ 2 ^ (n - 2) := begy_e3_n13_averaging_threshold hn hM_cube
  have hex_fiber : ∃ t : Fin k → Option Sigma,
      upsilonExact n ≤ (Y'.filter fun y => fEnc y = t).card := by
    by_contra hlt
    push Not at hlt
    have hpart : Y'.card = ∑ t : Fin k → Option Sigma, (Y'.filter fun y => fEnc y = t).card := by
      rw [Finset.card_eq_sum_card_fiberwise (f := fEnc) (t := Finset.univ)]
      · intro y _; exact Finset.mem_univ _
    have hsum_le : ∑ t : Fin k → Option Sigma, (Y'.filter fun y => fEnc y = t).card ≤
        M * (upsilonExact n - 1) := by
      calc ∑ t : Fin k → Option Sigma, (Y'.filter fun y => fEnc y = t).card
          ≤ ∑ _t : Fin k → Option Sigma, (upsilonExact n - 1) :=
            Finset.sum_le_sum fun t _ => Nat.le_pred_of_lt (hlt t)
        _ = M * (upsilonExact n - 1) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    have hM_pos : 1 ≤ M := by
      rw [hM_eq]; exact Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hups_pos : 1 ≤ upsilonExact n := by
      dsimp only [upsilonExact]
      exact Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_add_left 2 _)
    have hlt_ups : M * (upsilonExact n - 1) < upsilonExact n * M := by
      rw [mul_comm (upsilonExact n) M]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hM_pos
    have hY_le : Y'.card ≤ M * (upsilonExact n - 1) := by
      rw [hpart]; exact hsum_le
    exact absurd hY'_card (Nat.not_le_of_lt (lt_of_le_of_lt hY_le (lt_of_lt_of_le hlt_ups hthresh)))
  obtain ⟨t, ht_card⟩ := hex_fiber
  let S := Y'.filter fun y => fEnc y = t
  let shift : Assignment n → Assignment n := vecXor (fun i => !(x₀ i))
  have hshift_inj : Function.Injective shift := by
    intro u v h
    have := congrArg (vecXor (fun i => !(x₀ i))) h
    simpa [shift, vecXor_assoc, vecXor_self] using this
  let Sshift := S.image shift
  have hSshift_card : upsilonExact n ≤ Sshift.card := by
    rw [Finset.card_image_of_injective S hshift_inj]
    exact ht_card
  obtain ⟨z₀, hz₀, z₁, hz₁, hzne, hdot⟩ := claim_3_1_for_parity x₀ hx₀_par Sshift hSshift_card
  rw [Finset.mem_image] at hz₀ hz₁
  obtain ⟨y₀, hy₀S, rfl⟩ := hz₀
  obtain ⟨y₁, hy₁S, rfl⟩ := hz₁
  have hy_ne : y₀ ≠ y₁ := fun h => hzne (congrArg shift h)
  rw [Finset.mem_filter] at hy₀S hy₁S
  have hy₀_mem : y₀ ∈ Y' := hy₀S.1
  have hy₁_mem : y₁ ∈ Y' := hy₁S.1
  have hy₀_t : fEnc y₀ = t := hy₀S.2
  have hy₁_t : fEnc y₁ = t := hy₁S.2
  rw [Finset.mem_filter] at hy₀_mem hy₁_mem
  have hy₀Y : vecParity y₀ = true := by
    have := hy₀_mem.1
    simp only [parityOneSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hy₁Y : vecParity y₁ = true := by
    have := hy₁_mem.1
    simp only [parityOneSet, Finset.mem_filter, Finset.mem_univ, true_and] at this
    exact this
  have hcntA : (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) x₀ y₀).take k)).1 ≤ b :=
    of_decide_eq_true hy₀_mem.2
  have htrace_eq : (π.recvTrace (noNoise Sigma) x₀ y₀).take k =
      (π.recvTrace (noNoise Sigma) x₀ y₁).take k := by
    apply encTracePrefix_inj_on_le k _ _ (List.length_take_le _ _) (List.length_take_le _ _)
    exact hy₀_t.trans hy₁_t.symm
  obtain ⟨hx₁_par, hx₁_ne, hdisj1, hdisj2, _⟩ :=
    claim_3_3_repaired x₀ y₀ y₁ hx₀_par hy₀Y hy₁Y hy_ne hdot
  exact ⟨x₀, makeConfusedX' x₀ y₀ y₁, y₀, y₁, hx₀_par, hx₁_par, hy₀Y, hy₁Y,
    hx₁_ne.symm, hy_ne, htrace_eq, hcntA, hdisj1, hdisj2⟩

/-! ## Section 4: Interactive `KW_par` `(1/5, 1/5)` Impossibility (`Theorem 3.4`) -/

/-- Noise pattern supported strictly on the received path `T` where `mask` is `true`:
at prefix `hist = T.take i` (`i < T.length`), if `mask.getD i false = true` it injects
`some T[i]`; everywhere else it returns `none`. -/
def pathOnlyNoise {Sigma : Type} [DecidableEq Sigma]
    (T : List Sigma) (mask : List Bool) : NoisePattern Sigma :=
  fun hist =>
    if h : hist.length < T.length then
      if hist = T.take hist.length ∧ mask.getD hist.length false = true then
        some (T[hist.length])
      else none
    else none

private theorem execFrom_noNoise_indep {X Y Sigma Out : Type} [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (x : X) (y : Y) (h₁ h₂ : List Sigma) :
    (π.execFrom (noNoise Sigma) x y h₁).2.1 = (π.execFrom (noNoise Sigma) x y h₂).2.1 := by
  induction π generalizing h₁ h₂ with
  | leaf _ => rfl
  | alice send next ih =>
      simp only [FeedbackProto.execFrom, noNoise]
      exact congrArg _ (ih (send x) (h₁ ++ [send x]) (h₂ ++ [send x]))
  | bob send next ih =>
      simp only [FeedbackProto.execFrom, noNoise]
      exact congrArg _ (ih (send y) (h₁ ++ [send y]) (h₂ ++ [send y]))

private theorem isPathABBudget_none_of_off_path {X Y Sigma Out : Type} [DecidableEq Sigma]
    (π : FeedbackProto X Y Sigma Out) (T : List Sigma) (mask : List Bool)
    (a b : Nat) (hist : List Sigma)
    (hoff : ¬ (hist.length ≤ T.length ∧ hist = T.take hist.length)) :
    π.IsPathABBudget (pathOnlyNoise T mask) a b hist := by
  induction π generalizing hist with
  | leaf _ => trivial
  | alice _ next ih =>
      have hnone : pathOnlyNoise T mask hist = none := by
        dsimp only [pathOnlyNoise]
        split_ifs with hlt hcond
        · exfalso; exact hoff ⟨Nat.le_of_lt hlt, hcond.1⟩
        · rfl
        · rfl
      simp only [FeedbackProto.IsPathABBudget, hnone]
      intro σ
      apply ih σ (hist ++ [σ])
      rintro ⟨hlen, heq⟩
      apply hoff
      have hlen' : hist.length ≤ T.length := Nat.le_trans (Nat.le_succ _) (by simpa using hlen)
      refine ⟨hlen', ?_⟩
      have ht := congrArg (fun l : List Sigma => l.take hist.length) heq
      have h1 : (hist ++ [σ]).take hist.length = hist := by simp
      have h2 : (T.take (hist ++ [σ]).length).take hist.length = T.take hist.length := by
        rw [List.take_take, Nat.min_eq_left (by simp)]
      exact h1.symm.trans (ht.trans h2)
  | bob _ next ih =>
      have hnone : pathOnlyNoise T mask hist = none := by
        dsimp only [pathOnlyNoise]
        split_ifs with hlt hcond
        · exfalso; exact hoff ⟨Nat.le_of_lt hlt, hcond.1⟩
        · rfl
        · rfl
      simp only [FeedbackProto.IsPathABBudget, hnone]
      intro σ
      apply ih σ (hist ++ [σ])
      rintro ⟨hlen, heq⟩
      apply hoff
      have hlen' : hist.length ≤ T.length := Nat.le_trans (Nat.le_succ _) (by simpa using hlen)
      refine ⟨hlen', ?_⟩
      have ht := congrArg (fun l : List Sigma => l.take hist.length) heq
      have h1 : (hist ++ [σ]).take hist.length = hist := by simp
      have h2 : (T.take (hist ++ [σ]).length).take hist.length = T.take hist.length := by
        rw [List.take_take, Nat.min_eq_left (by simp)]
      exact h1.symm.trans (ht.trans h2)

/-- **4-stage attack builder (`T = T_1 T_2 T_3 T_4`):** Given `(x₀, x₁, y₀, y₁)` and parameter
`bBudget ≥ 1`, walks down `π` producing `(leafOut, stepList)` where each step records
`(isAlice, phase, sym)`. Phase 1 runs for `2 * bBudget` steps using `(x₀, y₀)`; Phase 2 runs
until `bBudget` Bob steps using `(x₁, y₀)`; Phase 3 runs until `bBudget` Bob steps using
`(x₁, y₁)`; Phase 4 finishes using `(x₁, y₀)`. -/
def walkAttack {X Y Sigma Out : Type}
    (bBudget : Nat) (x₀ x₁ : X) (y₀ y₁ : Y)
    (π : FeedbackProto X Y Sigma Out) (phase p1Rem bRem : Nat) :
    Out × List (Bool × Nat × Sigma) :=
  match π with
  | .leaf out => (out, [])
  | .alice send next =>
      let sym := if phase == 1 then send x₀ else send x₁
      let nextPhase := if phase == 1 then (if p1Rem ≤ 1 then 2 else 1) else phase
      let nextP1 := if phase == 1 then (if p1Rem ≤ 1 then 0 else p1Rem - 1) else 0
      let nextB := if phase == 1 then (if p1Rem ≤ 1 then bBudget else bRem) else bRem
      let sub := walkAttack bBudget x₀ x₁ y₀ y₁ (next sym) nextPhase nextP1 nextB
      (sub.1, (true, phase, sym) :: sub.2)
  | .bob send next =>
      let sym := if phase == 3 then send y₁ else send y₀
      let nextPhase :=
        if phase == 1 then (if p1Rem ≤ 1 then 2 else 1)
        else if phase == 2 then (if bRem ≤ 1 then 3 else 2)
        else if phase == 3 then (if bRem ≤ 1 then 4 else 3)
        else 4
      let nextP1 := if phase == 1 then (if p1Rem ≤ 1 then 0 else p1Rem - 1) else 0
      let nextB :=
        if phase == 1 then (if p1Rem ≤ 1 then bBudget else bRem)
        else if phase == 2 then (if bRem ≤ 1 then bBudget else bRem - 1)
        else if phase == 3 then (if bRem ≤ 1 then 0 else bRem - 1)
        else 0
      let sub := walkAttack bBudget x₀ x₁ y₀ y₁ (next sym) nextPhase nextP1 nextB
      (sub.1, (false, phase, sym) :: sub.2)

private def cntA1 {Sigma : Type} (steps : List (Bool × Nat × Sigma)) : Nat :=
  (steps.filter fun s => s.1 && s.2.1 == 1).length

private def cntA234 {Sigma : Type} (steps : List (Bool × Nat × Sigma)) : Nat :=
  (steps.filter fun s => s.1 && s.2.1 != 1).length

private def cntB2 {Sigma : Type} (steps : List (Bool × Nat × Sigma)) : Nat :=
  (steps.filter fun s => !s.1 && s.2.1 == 2).length

private def cntB3 {Sigma : Type} (steps : List (Bool × Nat × Sigma)) : Nat :=
  (steps.filter fun s => !s.1 && s.2.1 == 3).length

private theorem cntA1_cons_alice {Sigma : Type} (ph : Nat) (s : Sigma)
    (rest : List (Bool × Nat × Sigma)) :
    cntA1 ((true, ph, s) :: rest) = cntA1 rest + (if ph = 1 then 1 else 0) := by
  dsimp only [cntA1]
  by_cases hp : ph = 1 <;> simp [hp]

private theorem cntA1_cons_bob {Sigma : Type} (ph : Nat) (s : Sigma)
    (rest : List (Bool × Nat × Sigma)) :
    cntA1 ((false, ph, s) :: rest) = cntA1 rest := rfl

private theorem cntA234_cons_alice {Sigma : Type} (ph : Nat) (s : Sigma)
    (rest : List (Bool × Nat × Sigma)) :
    cntA234 ((true, ph, s) :: rest) = cntA234 rest + (if ph = 1 then 0 else 1) := by
  dsimp only [cntA234]
  by_cases hp : ph = 1 <;> simp [hp]

private theorem cntA234_cons_bob {Sigma : Type} (ph : Nat) (s : Sigma)
    (rest : List (Bool × Nat × Sigma)) :
    cntA234 ((false, ph, s) :: rest) = cntA234 rest := rfl

private theorem cntB2_cons_alice {Sigma : Type} (ph : Nat) (s : Sigma)
    (rest : List (Bool × Nat × Sigma)) :
    cntB2 ((true, ph, s) :: rest) = cntB2 rest := rfl

private theorem cntB2_cons_bob {Sigma : Type} (ph : Nat) (s : Sigma)
    (rest : List (Bool × Nat × Sigma)) :
    cntB2 ((false, ph, s) :: rest) = cntB2 rest + (if ph = 2 then 1 else 0) := by
  dsimp only [cntB2]
  by_cases hp : ph = 2 <;> simp [hp]

private theorem cntB3_cons_alice {Sigma : Type} (ph : Nat) (s : Sigma)
    (rest : List (Bool × Nat × Sigma)) :
    cntB3 ((true, ph, s) :: rest) = cntB3 rest := rfl

private theorem cntB3_cons_bob {Sigma : Type} (ph : Nat) (s : Sigma)
    (rest : List (Bool × Nat × Sigma)) :
    cntB3 ((false, ph, s) :: rest) = cntB3 rest + (if ph = 3 then 1 else 0) := by
  dsimp only [cntB3]
  by_cases hp : ph = 3 <;> simp [hp]

private theorem countSpeakersPrefix_nil {X Y Sigma Out : Type}
    (π : FeedbackProto X Y Sigma Out) :
    π.countSpeakersPrefix [] = (0, 0) := by
  cases π <;> rfl

private theorem take_append_cons {α : Type} (l : List α) (a : α) (t : List α) :
    (l ++ a :: t).take (l.length + 1) = l ++ [a] := by
  induction l with
  | nil => simp
  | cons b l' ih => simp [ih]

private theorem pathOnlyNoise_eq_none {Sigma : Type} [DecidableEq Sigma]
    {T : List Sigma} {mask : List Bool} {pref : List Sigma}
    (hlen : pref.length < T.length) (htake : T.take pref.length = pref)
    (hmask : mask.getD pref.length false = false) :
    pathOnlyNoise T mask pref = none := by
  simp only [pathOnlyNoise, hlen, ↓reduceDIte, htake, hmask, Bool.false_eq_true, and_false,
    ↓reduceIte]

private theorem pathOnlyNoise_eq_some {Sigma : Type} [DecidableEq Sigma]
    {T : List Sigma} {mask : List Bool} {pref : List Sigma} {sym : Sigma}
    (hlen : pref.length < T.length) (htake : T.take pref.length = pref)
    (hmask : mask.getD pref.length false = true) (hget : T[pref.length] = sym) :
    pathOnlyNoise T mask pref = some sym := by
  simp only [pathOnlyNoise, hlen, ↓reduceDIte, htake, hmask, and_self, ↓reduceIte]
  exact congrArg some hget

private theorem walkAttack_steps_length_le_depth {X Y Sigma Out : Type}
    [Fintype Sigma] (bBudget : Nat) (x₀ x₁ : X) (y₀ y₁ : Y)
    (π : FeedbackProto X Y Sigma Out) (phase p1Rem bRem : Nat) :
    (walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem).2.length ≤ π.depth := by
  induction π generalizing phase p1Rem bRem with
  | leaf _ => simp [walkAttack, FeedbackProto.depth]
  | alice send next ih =>
      dsimp only [walkAttack, FeedbackProto.depth, List.length]
      let sym := if phase == 1 then send x₀ else send x₁
      have hsub := ih sym
        (if phase == 1 then (if p1Rem ≤ 1 then 2 else 1) else phase)
        (if phase == 1 then (if p1Rem ≤ 1 then 0 else p1Rem - 1) else 0)
        (if phase == 1 then (if p1Rem ≤ 1 then bBudget else bRem) else bRem)
      have hsup : (next sym).depth ≤ Finset.univ.sup (fun σ => (next σ).depth) :=
        Finset.le_sup (f := fun σ => (next σ).depth) (Finset.mem_univ sym)
      exact Nat.le_trans (Nat.succ_le_succ hsub) (Nat.succ_le_succ hsup)
  | bob send next ih =>
      dsimp only [walkAttack, FeedbackProto.depth, List.length]
      let sym := if phase == 3 then send y₁ else send y₀
      have hsub := ih sym
        (if phase == 1 then (if p1Rem ≤ 1 then 2 else 1)
          else if phase == 2 then (if bRem ≤ 1 then 3 else 2)
          else if phase == 3 then (if bRem ≤ 1 then 4 else 3) else 4)
        (if phase == 1 then (if p1Rem ≤ 1 then 0 else p1Rem - 1) else 0)
        (if phase == 1 then (if p1Rem ≤ 1 then bBudget else bRem)
          else if phase == 2 then (if bRem ≤ 1 then bBudget else bRem - 1)
          else if phase == 3 then (if bRem ≤ 1 then 0 else bRem - 1) else 0)
      have hsup : (next sym).depth ≤ Finset.univ.sup (fun σ => (next σ).depth) :=
        Finset.le_sup (f := fun σ => (next σ).depth) (Finset.mem_univ sym)
      exact Nat.le_trans (Nat.succ_le_succ hsub) (Nat.succ_le_succ hsup)

private theorem walkAttack_steps_phase_range {X Y Sigma Out : Type}
    (bBudget : Nat) (x₀ x₁ : X) (y₀ y₁ : Y)
    (π : FeedbackProto X Y Sigma Out) (phase p1Rem bRem : Nat)
    (hph : 1 ≤ phase ∧ phase ≤ 4) :
    ∀ s ∈ (walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem).2,
      1 ≤ s.2.1 ∧ s.2.1 ≤ 4 := by
  induction π generalizing phase p1Rem bRem with
  | leaf _ => intro s hs; simp [walkAttack] at hs
  | alice send next ih =>
      intro s hs
      dsimp only [walkAttack] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hph
      · refine ih _ _ _ _ ?_ s hs
        rcases hph with ⟨h1, h4⟩
        simp only [beq_iff_eq]
        split_ifs <;> omega
  | bob send next ih =>
      intro s hs
      dsimp only [walkAttack] at hs
      rcases List.mem_cons.mp hs with rfl | hs
      · exact hph
      · refine ih _ _ _ _ ?_ s hs
        rcases hph with ⟨h1, h4⟩
        simp only [beq_iff_eq]
        split_ifs <;> omega

private theorem walkAttack_phase_ge_two_no_cntA1 {X Y Sigma Out : Type}
    (bBudget : Nat) (x₀ x₁ : X) (y₀ y₁ : Y)
    (π : FeedbackProto X Y Sigma Out) (phase p1Rem bRem : Nat)
    (hge : 2 ≤ phase) :
    cntA1 (walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem).2 = 0 := by
  induction π generalizing phase p1Rem bRem with
  | leaf _ => rfl
  | alice send next ih =>
      dsimp only [walkAttack]
      rw [cntA1_cons_alice]
      have hp1 : phase ≠ 1 := by omega
      have hbeq : (phase == 1) = false := beq_false_of_ne hp1
      have hsub := ih (if phase == 1 then send x₀ else send x₁)
        (if phase == 1 then (if p1Rem ≤ 1 then 2 else 1) else phase)
        (if phase == 1 then (if p1Rem ≤ 1 then 0 else p1Rem - 1) else 0)
        (if phase == 1 then (if p1Rem ≤ 1 then bBudget else bRem) else bRem)
        (by simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; exact hge)
      rw [hsub]
      simp [hp1]
  | bob send next ih =>
      dsimp only [walkAttack]
      rw [cntA1_cons_bob]
      have hp1 : phase ≠ 1 := by omega
      have hbeq : (phase == 1) = false := beq_false_of_ne hp1
      have hsub := ih (if phase == 3 then send y₁ else send y₀)
        (if phase == 1 then (if p1Rem ≤ 1 then 2 else 1)
          else if phase == 2 then (if bRem ≤ 1 then 3 else 2)
          else if phase == 3 then (if bRem ≤ 1 then 4 else 3) else 4)
        (if phase == 1 then (if p1Rem ≤ 1 then 0 else p1Rem - 1) else 0)
        (if phase == 1 then (if p1Rem ≤ 1 then bBudget else bRem)
          else if phase == 2 then (if bRem ≤ 1 then bBudget else bRem - 1)
          else if phase == 3 then (if bRem ≤ 1 then 0 else bRem - 1) else 0)
        (by simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega)
      exact hsub

private theorem walkAttack_cntA1_eq {X Y Sigma Out : Type} [DecidableEq Sigma]
    (bBudget : Nat) (x₀ x₁ : X) (y₀ y₁ : Y)
    (π : FeedbackProto X Y Sigma Out) (p1Rem bRem : Nat) (hp : 1 ≤ p1Rem) :
    cntA1 (walkAttack bBudget x₀ x₁ y₀ y₁ π 1 p1Rem bRem).2 =
      (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) x₀ y₀).take p1Rem)).1 := by
  induction π generalizing p1Rem bRem with
  | leaf _ => simp [walkAttack, cntA1, FeedbackProto.countSpeakersPrefix]
  | alice send next ih =>
      dsimp only [walkAttack, FeedbackProto.recvTrace, FeedbackProto.execFrom, noNoise]
      rw [List.nil_append, cntA1_cons_alice]
      have htake : (send x₀ :: ((next (send x₀)).execFrom (noNoise Sigma) x₀ y₀
          [send x₀]).2.1).take p1Rem =
          send x₀ :: (((next (send x₀)).recvTrace (noNoise Sigma) x₀ y₀).take (p1Rem - 1)) := by
        cases p1Rem with
        | zero => omega
        | succ k =>
            simp only [List.take_succ_cons, FeedbackProto.recvTrace]
            congr 2
            exact execFrom_noNoise_indep (next (send x₀)) x₀ y₀ [send x₀] []
      rw [htake]
      simp only [FeedbackProto.countSpeakersPrefix, BEq.rfl, ↓reduceIte]
      by_cases hp1 : p1Rem ≤ 1
      · have hk0 : p1Rem - 1 = 0 := by omega
        have hzero := walkAttack_phase_ge_two_no_cntA1 bBudget x₀ x₁ y₀ y₁ (next (send x₀))
          2 0 bBudget (by omega)
        simp only [hp1, Bool.false_eq_true, ↓reduceIte]
        rw [hzero, hk0, List.take_zero, countSpeakersPrefix_nil]
      · have hp' : 1 ≤ p1Rem - 1 := by omega
        have hsub := ih (send x₀) (p1Rem - 1) bRem hp'
        simp only [hp1, Bool.false_eq_true, ↓reduceIte]
        rw [hsub]
  | bob send next ih =>
      dsimp only [walkAttack, FeedbackProto.recvTrace, FeedbackProto.execFrom, noNoise]
      rw [List.nil_append, cntA1_cons_bob]
      have htake : (send y₀ :: ((next (send y₀)).execFrom (noNoise Sigma) x₀ y₀
          [send y₀]).2.1).take p1Rem =
          send y₀ :: (((next (send y₀)).recvTrace (noNoise Sigma) x₀ y₀).take (p1Rem - 1)) := by
        cases p1Rem with
        | zero => omega
        | succ k =>
            simp only [List.take_succ_cons, FeedbackProto.recvTrace]
            congr 2
            exact execFrom_noNoise_indep (next (send y₀)) x₀ y₀ [send y₀] []
      rw [htake]
      simp only [FeedbackProto.countSpeakersPrefix, BEq.rfl, Nat.reduceBeqDiff, ↓reduceIte]
      by_cases hp1 : p1Rem ≤ 1
      · have hk0 : p1Rem - 1 = 0 := by omega
        have hzero := walkAttack_phase_ge_two_no_cntA1 bBudget x₀ x₁ y₀ y₁ (next (send y₀))
          2 0 bBudget (by omega)
        simp only [hp1, Bool.false_eq_true, ↓reduceIte]
        rw [hzero, hk0, List.take_zero, countSpeakersPrefix_nil]
      · have hp' : 1 ≤ p1Rem - 1 := by omega
        have hsub := ih (send y₀) (p1Rem - 1) bRem hp'
        simp only [hp1, Bool.false_eq_true, ↓reduceIte]
        exact hsub

private theorem walkAttack_cntB2_cntB3_bounds {X Y Sigma Out : Type}
    (bBudget : Nat) (x₀ x₁ : X) (y₀ y₁ : Y) (hb : 1 ≤ bBudget)
    (π : FeedbackProto X Y Sigma Out) (phase p1Rem bRem : Nat)
    (hph : 1 ≤ phase ∧ phase ≤ 4)
    (hb2 : phase = 2 → 1 ≤ bRem ∧ bRem ≤ bBudget)
    (hb3 : phase = 3 → 1 ≤ bRem ∧ bRem ≤ bBudget) :
    let res := walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem
    (phase = 1 → cntB2 res.2 ≤ bBudget ∧ cntB3 res.2 ≤ bBudget) ∧
    (phase = 2 → cntB2 res.2 ≤ bRem ∧ cntB3 res.2 ≤ bBudget) ∧
    (phase = 3 → cntB2 res.2 = 0 ∧ cntB3 res.2 ≤ bRem) ∧
    (phase = 4 → cntB2 res.2 = 0 ∧ cntB3 res.2 = 0) := by
  induction π generalizing phase p1Rem bRem with
  | leaf _ =>
      simp only [walkAttack, cntB2, cntB3, List.filter_nil, List.length_nil]
      refine ⟨fun _ => by simp, fun _ => by simp, fun _ => by simp, fun _ => by simp⟩
  | alice send next ih =>
      rcases hph with ⟨hph1, hph4⟩
      rcases Nat.lt_trichotomy phase 2 with h1 | h2 | h34
      · have hp : phase = 1 := by omega
        subst hp
        dsimp only [walkAttack]
        simp only [BEq.rfl, Bool.false_eq_true, ↓reduceIte, cntB2_cons_alice, cntB3_cons_alice]
        by_cases hp1 : p1Rem ≤ 1
        · have hsub := ih (send x₀) 2 0 bBudget ⟨by omega, by omega⟩
            (fun _ => ⟨hb, le_refl _⟩) (fun h => by omega)
          simp only [hp1, ↓reduceIte]
          exact ⟨fun _ => hsub.2.1 rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · have hsub := ih (send x₀) 1 (p1Rem - 1) bRem ⟨by omega, by omega⟩
            (fun h => by omega) (fun h => by omega)
          simp only [hp1, ↓reduceIte]
          exact ⟨fun _ => hsub.1 rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
      · subst h2
        dsimp only [walkAttack]
        simp only [Nat.reduceBeqDiff, Bool.false_eq_true, ↓reduceIte,
          cntB2_cons_alice, cntB3_cons_alice]
        have hsub := ih (send x₁) 2 0 bRem ⟨by omega, by omega⟩ hb2 (fun h => by omega)
        exact ⟨fun h => by omega, fun _ => hsub.2.1 rfl, fun h => by omega, fun h => by omega⟩
      · have hp : phase = 3 ∨ phase = 4 := by omega
        rcases hp with rfl | rfl
        · dsimp only [walkAttack]
          simp only [Nat.reduceBeqDiff, Bool.false_eq_true, ↓reduceIte,
            cntB2_cons_alice, cntB3_cons_alice]
          have hsub := ih (send x₁) 3 0 bRem ⟨by omega, by omega⟩ (fun h => by omega) hb3
          exact ⟨fun h => by omega, fun h => by omega, fun _ => hsub.2.2.1 rfl, fun h => by omega⟩
        · dsimp only [walkAttack]
          simp only [Nat.reduceBeqDiff, Bool.false_eq_true, ↓reduceIte,
            cntB2_cons_alice, cntB3_cons_alice]
          have hsub := ih (send x₁) 4 0 bRem ⟨by omega, by omega⟩
            (fun h => by omega) (fun h => by omega)
          exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => hsub.2.2.2 rfl⟩
  | bob send next ih =>
      rcases hph with ⟨hph1, hph4⟩
      rcases Nat.lt_trichotomy phase 2 with h1 | h2 | h34
      · have hp : phase = 1 := by omega
        subst hp
        dsimp only [walkAttack]
        simp only [Nat.reduceBeqDiff, BEq.rfl, Bool.false_eq_true, ↓reduceIte,
          cntB2_cons_bob, cntB3_cons_bob]
        by_cases hp1 : p1Rem ≤ 1
        · have hsub := ih (send y₀) 2 0 bBudget ⟨by omega, by omega⟩
            (fun _ => ⟨hb, le_refl _⟩) (fun h => by omega)
          simp only [hp1, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun _ => hsub.2.1 rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · have hsub := ih (send y₀) 1 (p1Rem - 1) bRem ⟨by omega, by omega⟩
            (fun h => by omega) (fun h => by omega)
          simp only [hp1, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun _ => hsub.1 rfl, fun h => by omega, fun h => by omega, fun h => by omega⟩
      · subst h2
        have hbr := hb2 rfl
        dsimp only [walkAttack]
        simp only [Nat.reduceBeqDiff, BEq.rfl, Bool.false_eq_true, ↓reduceIte,
          cntB2_cons_bob, cntB3_cons_bob, Nat.add_zero]
        by_cases hbr1 : bRem ≤ 1
        · have hsub := ih (send y₀) 3 0 bBudget ⟨by omega, by omega⟩
            (fun h => by omega) (fun _ => ⟨hb, le_refl _⟩)
          simp only [hbr1, Bool.false_eq_true, ↓reduceIte]
          rcases hsub.2.2.1 rfl with ⟨hc2, hc3⟩
          exact ⟨fun h => by omega, fun _ => ⟨by omega, hc3⟩, fun h => by omega, fun h => by omega⟩
        · have hsub := ih (send y₀) 2 0 (bRem - 1) ⟨by omega, by omega⟩
            (fun _ => ⟨by omega, by omega⟩) (fun h => by omega)
          simp only [hbr1, Bool.false_eq_true, ↓reduceIte]
          rcases hsub.2.1 rfl with ⟨hc2, hc3⟩
          exact ⟨fun h => by omega, fun _ => ⟨by omega, hc3⟩, fun h => by omega, fun h => by omega⟩
      · have hp : phase = 3 ∨ phase = 4 := by omega
        rcases hp with rfl | rfl
        · have hbr := hb3 rfl
          dsimp only [walkAttack]
          simp only [Nat.reduceBeqDiff, BEq.rfl, Bool.false_eq_true, ↓reduceIte,
            cntB2_cons_bob, cntB3_cons_bob, Nat.add_zero]
          by_cases hbr1 : bRem ≤ 1
          · have hsub := ih (send y₁) 4 0 0 ⟨by omega, by omega⟩
              (fun h => by omega) (fun h => by omega)
            simp only [hbr1, Bool.false_eq_true, ↓reduceIte]
            rcases hsub.2.2.2 rfl with ⟨hc2, hc3⟩
            exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨hc2, by omega⟩, fun h => by omega⟩
          · have hsub := ih (send y₁) 3 0 (bRem - 1) ⟨by omega, by omega⟩
              (fun h => by omega) (fun _ => ⟨by omega, by omega⟩)
            simp only [hbr1, Bool.false_eq_true, ↓reduceIte]
            rcases hsub.2.2.1 rfl with ⟨hc2, hc3⟩
            exact ⟨fun h => by omega, fun h => by omega, fun _ => ⟨hc2, by omega⟩, fun h => by omega⟩
        · dsimp only [walkAttack]
          simp only [Nat.reduceBeqDiff, Bool.false_eq_true, ↓reduceIte,
            cntB2_cons_bob, cntB3_cons_bob, Nat.add_zero]
          have hsub := ih (send y₀) 4 0 0 ⟨by omega, by omega⟩
            (fun h => by omega) (fun h => by omega)
          exact ⟨fun h => by omega, fun h => by omega, fun h => by omega, fun _ => hsub.2.2.2 rfl⟩

private theorem filter_length_le_length {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega

private theorem walkAttack_enteredP4_budget {X Y Sigma Out : Type}
    (bBudget : Nat) (x₀ x₁ : X) (y₀ y₁ : Y) (hb0 : 1 ≤ bBudget)
    (π : FeedbackProto X Y Sigma Out) (phase p1Rem bRem : Nat)
    (hph : 1 ≤ phase ∧ phase ≤ 4)
    (hp1 : phase = 1 → 1 ≤ p1Rem)
    (hb2 : phase = 2 → 1 ≤ bRem)
    (hb3 : phase = 3 → 1 ≤ bRem)
    (hep4 : (walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem).2.any (fun s => s.2.1 == 4) = true) :
    let res := walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem
    (phase = 1 → p1Rem + 2 * bBudget + cntA234 res.2 ≤ res.2.length) ∧
    (phase = 2 → bRem + bBudget + cntA234 res.2 ≤ res.2.length) ∧
    (phase = 3 → bRem + cntA234 res.2 ≤ res.2.length) := by
  induction π generalizing phase p1Rem bRem with
  | leaf _ => simp [walkAttack] at hep4
  | alice send next ih =>
      rcases hph with ⟨hph1, hph4⟩
      rcases Nat.lt_trichotomy phase 2 with h1 | h2 | h34
      · have hp : phase = 1 := by omega
        subst hp
        dsimp only [walkAttack] at hep4 ⊢
        simp only [BEq.rfl, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_or,
          cntA234_cons_alice, Nat.add_zero, List.length_cons] at hep4 ⊢
        by_cases hpr : p1Rem ≤ 1
        · have hp1' : p1Rem = 1 := by have := hp1 rfl; omega
          subst hp1'
          have hep' : (walkAttack bBudget x₀ x₁ y₀ y₁ (next (send x₀)) 2 0 bBudget).2.any
              (fun s => s.2.1 == 4) = true := by
            simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hep4; exact hep4
          have hsub := ih (send x₀) 2 0 bBudget ⟨by omega, by omega⟩
            (fun h => by omega) (fun _ => hb0) (fun h => by omega) hep'
          have h2 := hsub.2.1 rfl
          simp only [hpr, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun _ => by omega, fun h => by omega, fun h => by omega⟩
        · have hep' : (walkAttack bBudget x₀ x₁ y₀ y₁ (next (send x₀)) 1 (p1Rem - 1) bRem).2.any
              (fun s => s.2.1 == 4) = true := by
            simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hep4; exact hep4
          have hsub := ih (send x₀) 1 (p1Rem - 1) bRem ⟨by omega, by omega⟩
            (fun _ => by omega) (fun h => by omega) (fun h => by omega) hep'
          have h1s := hsub.1 rfl
          simp only [hpr, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun _ => by omega, fun h => by omega, fun h => by omega⟩
      · subst h2
        dsimp only [walkAttack] at hep4 ⊢
        simp only [Nat.reduceBeqDiff, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_or,
          cntA234_cons_alice, List.length_cons] at hep4 ⊢
        have he2 : (if (2 : Nat) = 1 then (0 : Nat) else 1) = 1 := by decide
        rw [he2]
        have hsub := ih (send x₁) 2 0 bRem ⟨by omega, by omega⟩
          (fun h => by omega) hb2 (fun h => by omega) hep4
        have h2s := hsub.2.1 rfl
        exact ⟨fun h => by omega, fun _ => by omega, fun h => by omega⟩
      · have hp : phase = 3 ∨ phase = 4 := by omega
        rcases hp with rfl | rfl
        · dsimp only [walkAttack] at hep4 ⊢
          simp only [Nat.reduceBeqDiff, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_or,
            cntA234_cons_alice, List.length_cons] at hep4 ⊢
          have he3 : (if (3 : Nat) = 1 then (0 : Nat) else 1) = 1 := by decide
          rw [he3]
          have hsub := ih (send x₁) 3 0 bRem ⟨by omega, by omega⟩
            (fun h => by omega) (fun h => by omega) hb3 hep4
          have h3s := hsub.2.2 rfl
          exact ⟨fun h => by omega, fun h => by omega, fun _ => by omega⟩
        · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩
  | bob send next ih =>
      rcases hph with ⟨hph1, hph4⟩
      rcases Nat.lt_trichotomy phase 2 with h1 | h2 | h34
      · have hp : phase = 1 := by omega
        subst hp
        dsimp only [walkAttack] at hep4 ⊢
        simp only [Nat.reduceBeqDiff, BEq.rfl, Bool.false_eq_true, ↓reduceIte,
          List.any_cons, Bool.false_or, cntA234_cons_bob, List.length_cons] at hep4 ⊢
        by_cases hpr : p1Rem ≤ 1
        · have hp1' : p1Rem = 1 := by have := hp1 rfl; omega
          subst hp1'
          have hep' : (walkAttack bBudget x₀ x₁ y₀ y₁ (next (send y₀)) 2 0 bBudget).2.any
              (fun s => s.2.1 == 4) = true := by
            simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hep4; exact hep4
          have hsub := ih (send y₀) 2 0 bBudget ⟨by omega, by omega⟩
            (fun h => by omega) (fun _ => hb0) (fun h => by omega) hep'
          have h2 := hsub.2.1 rfl
          simp only [hpr, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun _ => by omega, fun h => by omega, fun h => by omega⟩
        · have hep' : (walkAttack bBudget x₀ x₁ y₀ y₁ (next (send y₀)) 1 (p1Rem - 1) bRem).2.any
              (fun s => s.2.1 == 4) = true := by
            simp only [hpr, Bool.false_eq_true, ↓reduceIte] at hep4; exact hep4
          have hsub := ih (send y₀) 1 (p1Rem - 1) bRem ⟨by omega, by omega⟩
            (fun _ => by omega) (fun h => by omega) (fun h => by omega) hep'
          have h1s := hsub.1 rfl
          simp only [hpr, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun _ => by omega, fun h => by omega, fun h => by omega⟩
      · subst h2
        have hbr := hb2 rfl
        dsimp only [walkAttack] at hep4 ⊢
        simp only [Nat.reduceBeqDiff, BEq.rfl, Bool.false_eq_true, ↓reduceIte,
          List.any_cons, Bool.false_or, cntA234_cons_bob, List.length_cons] at hep4 ⊢
        by_cases hbr1 : bRem ≤ 1
        · have hbrem1 : bRem = 1 := by omega
          subst hbrem1
          have hep' : (walkAttack bBudget x₀ x₁ y₀ y₁ (next (send y₀)) 3 0 bBudget).2.any
              (fun s => s.2.1 == 4) = true := by
            simp only [hbr1, Bool.false_eq_true, ↓reduceIte] at hep4; exact hep4
          have hsub := ih (send y₀) 3 0 bBudget ⟨by omega, by omega⟩
            (fun h => by omega) (fun h => by omega) (fun _ => hb0) hep'
          have h3s := hsub.2.2 rfl
          simp only [hbr1, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => by omega, fun _ => by omega, fun h => by omega⟩
        · have hep' : (walkAttack bBudget x₀ x₁ y₀ y₁ (next (send y₀)) 2 0 (bRem - 1)).2.any
              (fun s => s.2.1 == 4) = true := by
            simp only [hbr1, Bool.false_eq_true, ↓reduceIte] at hep4; exact hep4
          have hsub := ih (send y₀) 2 0 (bRem - 1) ⟨by omega, by omega⟩
            (fun h => by omega) (fun _ => by omega) (fun h => by omega) hep'
          have h2s := hsub.2.1 rfl
          simp only [hbr1, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => by omega, fun _ => by omega, fun h => by omega⟩
      · have hp : phase = 3 ∨ phase = 4 := by omega
        rcases hp with rfl | rfl
        · have hbr := hb3 rfl
          dsimp only [walkAttack] at hep4 ⊢
          simp only [Nat.reduceBeqDiff, BEq.rfl, Bool.false_eq_true, ↓reduceIte,
            List.any_cons, Bool.false_or, cntA234_cons_bob, List.length_cons] at hep4 ⊢
          by_cases hbr1 : bRem ≤ 1
          · have hbrem1 : bRem = 1 := by omega
            subst hbrem1
            have hle := filter_length_le_length (fun s : Bool × Nat × Sigma => s.1 && s.2.1 != 1)
              (walkAttack bBudget x₀ x₁ y₀ y₁ (next (send y₁)) 4 0 0).2
            simp only [hbr1, Bool.false_eq_true, ↓reduceIte]
            dsimp only [cntA234]
            exact ⟨fun h => by omega, fun h => by omega, fun _ => by omega⟩
          · have hep' : (walkAttack bBudget x₀ x₁ y₀ y₁ (next (send y₁)) 3 0 (bRem - 1)).2.any
                (fun s => s.2.1 == 4) = true := by
              simp only [hbr1, Bool.false_eq_true, ↓reduceIte] at hep4; exact hep4
            have hsub := ih (send y₁) 3 0 (bRem - 1) ⟨by omega, by omega⟩
              (fun h => by omega) (fun h => by omega) (fun _ => by omega) hep'
            have h3s := hsub.2.2 rfl
            simp only [hbr1, Bool.false_eq_true, ↓reduceIte]
            exact ⟨fun h => by omega, fun h => by omega, fun _ => by omega⟩
        · exact ⟨fun h => by omega, fun h => by omega, fun h => by omega⟩

private theorem walkAttack_sim_and_budget {X Y Sigma Out : Type} [DecidableEq Sigma]
    (bBudget : Nat) (x₀ x₁ : X) (y₀ y₁ : Y)
    (π : FeedbackProto X Y Sigma Out) (x : X) (y : Y)
    (p : Bool × Nat → Bool) (y1P1Ok : Bool)
    (T : List Sigma) (mask : List Bool)
    (phase p1Rem bRem a b : Nat) (pref : List Sigma) (mPref : List Bool)
    (hmLen : mPref.length = pref.length)
    (hT : T = pref ++ (walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem).2.map (fun s => s.2.2))
    (hMask : mask = mPref ++
      (walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem).2.map (fun s => p (s.1, s.2.1)))
    (hph : 1 ≤ phase ∧ phase ≤ 4)
    (hP1Agree : phase = 1 → 1 ≤ p1Rem ∧
      (π.recvTrace (noNoise Sigma) x₀ y₀).take p1Rem =
        (π.recvTrace (noNoise Sigma) x₀ y₁).take p1Rem)
    (hAlice : ∀ s ∈ (walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem).2,
      s.1 = true → p (true, s.2.1) = false → (s.2.1 = 1 → x = x₀) ∧ (s.2.1 ≠ 1 → x = x₁))
    (hBob : ∀ s ∈ (walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem).2,
      s.1 = false → p (false, s.2.1) = false →
      (s.2.1 = 3 → y = y₁) ∧ (s.2.1 ≠ 3 → y = y₀ ∨ (s.2.1 = 1 ∧ y1P1Ok = true ∧ y = y₁)))
    (hBudgetA : ((walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem).2.filter
      (fun s => s.1 && p (s.1, s.2.1))).length ≤ a)
    (hBudgetB : ((walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem).2.filter
      (fun s => !s.1 && p (s.1, s.2.1))).length ≤ b) :
    π.IsPathABBudget (pathOnlyNoise T mask) a b pref ∧
    (π.execFrom (pathOnlyNoise T mask) x y pref).1 =
      (walkAttack bBudget x₀ x₁ y₀ y₁ π phase p1Rem bRem).1 := by
  induction π generalizing phase p1Rem bRem a b pref mPref with
  | leaf out => exact ⟨trivial, rfl⟩
  | alice send next ih =>
      let sym := if phase == 1 then send x₀ else send x₁
      let nextPhase := if phase == 1 then (if p1Rem ≤ 1 then 2 else 1) else phase
      let nextP1 := if phase == 1 then (if p1Rem ≤ 1 then 0 else p1Rem - 1) else 0
      let nextB := if phase == 1 then (if p1Rem ≤ 1 then bBudget else bRem) else bRem
      let sub := walkAttack bBudget x₀ x₁ y₀ y₁ (next sym) nextPhase nextP1 nextB
      have hwalk_eq : walkAttack bBudget x₀ x₁ y₀ y₁ (.alice send next) phase p1Rem bRem =
          (sub.1, (true, phase, sym) :: sub.2) := rfl
      rw [hwalk_eq] at hT hMask hAlice hBob hBudgetA hBudgetB ⊢
      have hlenLT : pref.length < T.length := by
        rw [hT, List.length_append, List.length_map, List.length_cons]
        omega
      have htakeT : T.take pref.length = pref := by rw [hT]; simp
      have hTget : T[pref.length] = sym := by simp [hT]
      have hmaskGet : mask.getD pref.length false = p (true, phase) := by
        rw [hMask, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hmLen,
          Nat.sub_self, List.map_cons, List.getElem?_cons_zero]
        rfl
      have hP1Next : nextPhase = 1 → 1 ≤ nextP1 ∧
          ((next sym).recvTrace (noNoise Sigma) x₀ y₀).take nextP1 =
            ((next sym).recvTrace (noNoise Sigma) x₀ y₁).take nextP1 := by
        intro hnp
        have hp1 : phase = 1 := by
          dsimp only [nextPhase] at hnp
          simp only [beq_iff_eq] at hnp
          split_ifs at hnp <;> omega
        have hnot1 : ¬ (p1Rem ≤ 1) := by
          dsimp only [nextPhase] at hnp
          have hb1 : (phase == 1) = true := beq_iff_eq.mpr hp1
          simp only [hb1, ↓reduceIte] at hnp
          intro hle; simp only [hle, ↓reduceIte] at hnp; omega
        obtain ⟨hpr1, htr⟩ := hP1Agree hp1
        have hnp1 : nextP1 = p1Rem - 1 := by
          dsimp only [nextP1]
          have hb1 : (phase == 1) = true := beq_iff_eq.mpr hp1
          simp [hb1, hnot1]
        rw [hnp1]
        refine ⟨by omega, ?_⟩
        have hsym0 : sym = send x₀ := by simp [sym, hp1]
        rw [hsym0]
        simp only [FeedbackProto.recvTrace, FeedbackProto.execFrom, noNoise, List.nil_append] at htr
        have ht0 : (send x₀ :: ((next (send x₀)).execFrom (noNoise Sigma) x₀ y₀
            [send x₀]).2.1).take p1Rem =
            send x₀ :: (((next (send x₀)).recvTrace (noNoise Sigma) x₀ y₀).take (p1Rem - 1)) := by
          cases p1Rem with
          | zero => omega
          | succ k =>
              simp only [List.take_succ_cons, FeedbackProto.recvTrace]
              congr 2; exact execFrom_noNoise_indep (next (send x₀)) x₀ y₀ [send x₀] []
        have ht1 : (send x₀ :: ((next (send x₀)).execFrom (noNoise Sigma) x₀ y₁
            [send x₀]).2.1).take p1Rem =
            send x₀ :: (((next (send x₀)).recvTrace (noNoise Sigma) x₀ y₁).take (p1Rem - 1)) := by
          cases p1Rem with
          | zero => omega
          | succ k =>
              simp only [List.take_succ_cons, FeedbackProto.recvTrace]
              congr 2; exact execFrom_noNoise_indep (next (send x₀)) x₀ y₁ [send x₀] []
        rw [ht0, ht1] at htr
        exact (List.cons.inj htr).2
      have hphNext : 1 ≤ nextPhase ∧ nextPhase ≤ 4 := by
        rcases hph with ⟨h1, h4⟩
        dsimp only [nextPhase]; split_ifs <;> omega
      have hTNext : T = (pref ++ [sym]) ++ sub.2.map (fun s => s.2.2) := by
        rw [hT]; simp [List.append_assoc]
      have hMNext : mask = (mPref ++ [p (true, phase)]) ++ sub.2.map (fun s => p (s.1, s.2.1)) := by
        rw [hMask]; simp [List.append_assoc]
      have hoff : ∀ σ ≠ sym, (next σ).IsPathABBudget (pathOnlyNoise T mask) a b (pref ++ [σ]) := by
        intro σ hne
        apply isPathABBudget_none_of_off_path
        rintro ⟨_, heq⟩
        have htake1 : T.take (pref.length + 1) = pref ++ [sym] := by
          rw [hT]; exact take_append_cons pref sym _
        have hlenEq : (pref ++ [σ]).length = pref.length + 1 := by simp
        rw [hlenEq, htake1] at heq
        exact hne (List.cons.inj (List.append_cancel_left heq)).1
      cases hflag : p (true, phase) with
      | false =>
          have hE : pathOnlyNoise T mask pref = none :=
            pathOnlyNoise_eq_none hlenLT htakeT (hmaskGet.trans hflag)
          have hsendx : send x = sym := by
            have ha := hAlice (true, phase, sym) (by simp) rfl hflag
            by_cases hp1 : phase = 1
            · rw [ha.1 hp1]; simp [sym, hp1]
            · rw [ha.2 hp1]; simp [sym, hp1]
          have hBA' : (sub.2.filter fun s => s.1 && p (s.1, s.2.1)).length ≤ a := by
            have hfl : ((true, phase, sym) :: sub.2).filter (fun s => s.1 && p (s.1, s.2.1)) =
                sub.2.filter (fun s => s.1 && p (s.1, s.2.1)) := by
              rw [List.filter_cons]; simp [hflag]
            rw [← hfl]; exact hBudgetA
          have hBB' : (sub.2.filter fun s => !s.1 && p (s.1, s.2.1)).length ≤ b := by
            have hfl : ((true, phase, sym) :: sub.2).filter (fun s => !s.1 && p (s.1, s.2.1)) =
                sub.2.filter (fun s => !s.1 && p (s.1, s.2.1)) := by
              rw [List.filter_cons]; simp
            rw [← hfl]; exact hBudgetB
          have hrec := ih sym nextPhase nextP1 nextB a b (pref ++ [sym]) (mPref ++ [p (true, phase)])
            (by simp [hmLen]) hTNext hMNext hphNext hP1Next
            (fun s hs => hAlice s (List.mem_cons_of_mem _ hs))
            (fun s hs => hBob s (List.mem_cons_of_mem _ hs)) hBA' hBB'
          constructor
          · simp only [FeedbackProto.IsPathABBudget, hE]
            intro σ
            by_cases hσ : σ = sym
            · subst hσ; exact hrec.1
            · exact hoff σ hσ
          · simp only [FeedbackProto.execFrom, hE, hsendx]
            exact hrec.2
      | true =>
          have hE : pathOnlyNoise T mask pref = some sym :=
            pathOnlyNoise_eq_some hlenLT htakeT (hmaskGet.trans hflag) hTget
          have ha1 : 1 ≤ a := by
            have hfl : ((true, phase, sym) :: sub.2).filter (fun s => s.1 && p (s.1, s.2.1)) =
                (true, phase, sym) :: sub.2.filter (fun s => s.1 && p (s.1, s.2.1)) := by
              rw [List.filter_cons]; simp [hflag]
            rw [hfl, List.length_cons] at hBudgetA
            omega
          have hBA' : (sub.2.filter fun s => s.1 && p (s.1, s.2.1)).length ≤ a - 1 := by
            have hfl : ((true, phase, sym) :: sub.2).filter (fun s => s.1 && p (s.1, s.2.1)) =
                (true, phase, sym) :: sub.2.filter (fun s => s.1 && p (s.1, s.2.1)) := by
              rw [List.filter_cons]; simp [hflag]
            rw [hfl, List.length_cons] at hBudgetA
            omega
          have hBB' : (sub.2.filter fun s => !s.1 && p (s.1, s.2.1)).length ≤ b := by
            have hfl : ((true, phase, sym) :: sub.2).filter (fun s => !s.1 && p (s.1, s.2.1)) =
                sub.2.filter (fun s => !s.1 && p (s.1, s.2.1)) := by
              rw [List.filter_cons]; simp
            rw [← hfl]; exact hBudgetB
          have hrec := ih sym nextPhase nextP1 nextB (a - 1) b (pref ++ [sym])
            (mPref ++ [p (true, phase)])
            (by simp [hmLen]) hTNext hMNext hphNext hP1Next
            (fun s hs => hAlice s (List.mem_cons_of_mem _ hs))
            (fun s hs => hBob s (List.mem_cons_of_mem _ hs)) hBA' hBB'
          constructor
          · simp only [FeedbackProto.IsPathABBudget, hE]
            exact ⟨ha1, hrec.1, fun σ hne => hoff σ hne⟩
          · simp only [FeedbackProto.execFrom, hE]
            exact hrec.2
  | bob send next ih =>
      let sym := if phase == 3 then send y₁ else send y₀
      let nextPhase :=
        if phase == 1 then (if p1Rem ≤ 1 then 2 else 1)
        else if phase == 2 then (if bRem ≤ 1 then 3 else 2)
        else if phase == 3 then (if bRem ≤ 1 then 4 else 3)
        else 4
      let nextP1 := if phase == 1 then (if p1Rem ≤ 1 then 0 else p1Rem - 1) else 0
      let nextB :=
        if phase == 1 then (if p1Rem ≤ 1 then bBudget else bRem)
        else if phase == 2 then (if bRem ≤ 1 then bBudget else bRem - 1)
        else if phase == 3 then (if bRem ≤ 1 then 0 else bRem - 1)
        else 0
      let sub := walkAttack bBudget x₀ x₁ y₀ y₁ (next sym) nextPhase nextP1 nextB
      have hwalk_eq : walkAttack bBudget x₀ x₁ y₀ y₁ (.bob send next) phase p1Rem bRem =
          (sub.1, (false, phase, sym) :: sub.2) := rfl
      rw [hwalk_eq] at hT hMask hAlice hBob hBudgetA hBudgetB ⊢
      have hlenLT : pref.length < T.length := by
        rw [hT, List.length_append, List.length_map, List.length_cons]
        omega
      have htakeT : T.take pref.length = pref := by rw [hT]; simp
      have hTget : T[pref.length] = sym := by simp [hT]
      have hmaskGet : mask.getD pref.length false = p (false, phase) := by
        rw [hMask, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hmLen,
          Nat.sub_self, List.map_cons, List.getElem?_cons_zero]
        rfl
      have hBobP1 : phase = 1 → send y₀ = send y₁ := by
        intro hp1
        obtain ⟨hpr1, htr⟩ := hP1Agree hp1
        simp only [FeedbackProto.recvTrace, FeedbackProto.execFrom, noNoise, List.nil_append] at htr
        have ht0 : (send y₀ :: ((next (send y₀)).execFrom (noNoise Sigma) x₀ y₀
            [send y₀]).2.1).take p1Rem =
            send y₀ :: (((next (send y₀)).recvTrace (noNoise Sigma) x₀ y₀).take (p1Rem - 1)) := by
          cases p1Rem with
          | zero => omega
          | succ k =>
              simp only [List.take_succ_cons, FeedbackProto.recvTrace]
              congr 2; exact execFrom_noNoise_indep (next (send y₀)) x₀ y₀ [send y₀] []
        have ht1 : (send y₁ :: ((next (send y₁)).execFrom (noNoise Sigma) x₀ y₁
            [send y₁]).2.1).take p1Rem =
            send y₁ :: (((next (send y₁)).recvTrace (noNoise Sigma) x₀ y₁).take (p1Rem - 1)) := by
          cases p1Rem with
          | zero => omega
          | succ k =>
              simp only [List.take_succ_cons, FeedbackProto.recvTrace]
              congr 2; exact execFrom_noNoise_indep (next (send y₁)) x₀ y₁ [send y₁] []
        rw [ht0, ht1] at htr
        exact (List.cons.inj htr).1
      have hP1Next : nextPhase = 1 → 1 ≤ nextP1 ∧
          ((next sym).recvTrace (noNoise Sigma) x₀ y₀).take nextP1 =
            ((next sym).recvTrace (noNoise Sigma) x₀ y₁).take nextP1 := by
        intro hnp
        have hp1 : phase = 1 := by
          dsimp only [nextPhase] at hnp
          simp only [beq_iff_eq] at hnp
          split_ifs at hnp <;> omega
        have hnot1 : ¬ (p1Rem ≤ 1) := by
          dsimp only [nextPhase] at hnp
          have hb1 : (phase == 1) = true := beq_iff_eq.mpr hp1
          simp only [hb1, ↓reduceIte] at hnp
          intro hle; simp only [hle, ↓reduceIte] at hnp; omega
        obtain ⟨hpr1, htr⟩ := hP1Agree hp1
        have hnp1 : nextP1 = p1Rem - 1 := by
          dsimp only [nextP1]
          have hb1 : (phase == 1) = true := beq_iff_eq.mpr hp1
          simp [hb1, hnot1]
        rw [hnp1]
        refine ⟨by omega, ?_⟩
        have hsym0 : sym = send y₀ := by simp [sym, hp1]
        have hy01 : send y₀ = send y₁ := hBobP1 hp1
        simp only [FeedbackProto.recvTrace, FeedbackProto.execFrom, noNoise, List.nil_append] at htr
        have ht0 : (send y₀ :: ((next (send y₀)).execFrom (noNoise Sigma) x₀ y₀
            [send y₀]).2.1).take p1Rem =
            send y₀ :: (((next (send y₀)).recvTrace (noNoise Sigma) x₀ y₀).take (p1Rem - 1)) := by
          cases p1Rem with
          | zero => omega
          | succ k =>
              simp only [List.take_succ_cons, FeedbackProto.recvTrace]
              congr 2; exact execFrom_noNoise_indep (next (send y₀)) x₀ y₀ [send y₀] []
        have ht1 : (send y₁ :: ((next (send y₁)).execFrom (noNoise Sigma) x₀ y₁
            [send y₁]).2.1).take p1Rem =
            send y₁ :: (((next (send y₁)).recvTrace (noNoise Sigma) x₀ y₁).take (p1Rem - 1)) := by
          cases p1Rem with
          | zero => omega
          | succ k =>
              simp only [List.take_succ_cons, FeedbackProto.recvTrace]
              congr 2; exact execFrom_noNoise_indep (next (send y₁)) x₀ y₁ [send y₁] []
        rw [ht0, ht1] at htr
        have htail := (List.cons.inj htr).2
        rw [hsym0]
        simpa [hy01] using htail
      have hphNext : 1 ≤ nextPhase ∧ nextPhase ≤ 4 := by
        rcases hph with ⟨h1, h4⟩
        dsimp only [nextPhase]; split_ifs <;> omega
      have hTNext : T = (pref ++ [sym]) ++ sub.2.map (fun s => s.2.2) := by
        rw [hT]; simp [List.append_assoc]
      have hMNext : mask = (mPref ++ [p (false, phase)]) ++ sub.2.map (fun s => p (s.1, s.2.1)) := by
        rw [hMask]; simp [List.append_assoc]
      have hoff : ∀ σ ≠ sym, (next σ).IsPathABBudget (pathOnlyNoise T mask) a b (pref ++ [σ]) := by
        intro σ hne
        apply isPathABBudget_none_of_off_path
        rintro ⟨_, heq⟩
        have htake1 : T.take (pref.length + 1) = pref ++ [sym] := by
          rw [hT]; exact take_append_cons pref sym _
        have hlenEq : (pref ++ [σ]).length = pref.length + 1 := by simp
        rw [hlenEq, htake1] at heq
        exact hne (List.cons.inj (List.append_cancel_left heq)).1
      cases hflag : p (false, phase) with
      | false =>
          have hE : pathOnlyNoise T mask pref = none :=
            pathOnlyNoise_eq_none hlenLT htakeT (hmaskGet.trans hflag)
          have hsendy : send y = sym := by
            have hb := hBob (false, phase, sym) (by simp) rfl hflag
            by_cases hp3 : phase = 3
            · rw [hb.1 hp3]; simp [sym, hp3]
            · rcases hb.2 hp3 with hy0 | ⟨hp1, _, hy1⟩
              · rw [hy0]; simp [sym, hp3]
              · have hpeq : phase = 1 := hp1
                dsimp only [sym]
                rw [hy1, ← hBobP1 hpeq, hpeq]
                simp
          have hBA' : (sub.2.filter fun s => s.1 && p (s.1, s.2.1)).length ≤ a := by
            have hfl : ((false, phase, sym) :: sub.2).filter (fun s => s.1 && p (s.1, s.2.1)) =
                sub.2.filter (fun s => s.1 && p (s.1, s.2.1)) := by
              rw [List.filter_cons]; simp
            rw [← hfl]; exact hBudgetA
          have hBB' : (sub.2.filter fun s => !s.1 && p (s.1, s.2.1)).length ≤ b := by
            have hfl : ((false, phase, sym) :: sub.2).filter (fun s => !s.1 && p (s.1, s.2.1)) =
                sub.2.filter (fun s => !s.1 && p (s.1, s.2.1)) := by
              rw [List.filter_cons]; simp [hflag]
            rw [← hfl]; exact hBudgetB
          have hrec := ih sym nextPhase nextP1 nextB a b (pref ++ [sym])
            (mPref ++ [p (false, phase)])
            (by simp [hmLen]) hTNext hMNext hphNext hP1Next
            (fun s hs => hAlice s (List.mem_cons_of_mem _ hs))
            (fun s hs => hBob s (List.mem_cons_of_mem _ hs)) hBA' hBB'
          constructor
          · simp only [FeedbackProto.IsPathABBudget, hE]
            intro σ
            by_cases hσ : σ = sym
            · subst hσ; exact hrec.1
            · exact hoff σ hσ
          · simp only [FeedbackProto.execFrom, hE, hsendy]
            exact hrec.2
      | true =>
          have hE : pathOnlyNoise T mask pref = some sym :=
            pathOnlyNoise_eq_some hlenLT htakeT (hmaskGet.trans hflag) hTget
          have hb1 : 1 ≤ b := by
            have hfl : ((false, phase, sym) :: sub.2).filter (fun s => !s.1 && p (s.1, s.2.1)) =
                (false, phase, sym) :: sub.2.filter (fun s => !s.1 && p (s.1, s.2.1)) := by
              rw [List.filter_cons]; simp [hflag]
            rw [hfl, List.length_cons] at hBudgetB
            omega
          have hBA' : (sub.2.filter fun s => s.1 && p (s.1, s.2.1)).length ≤ a := by
            have hfl : ((false, phase, sym) :: sub.2).filter (fun s => s.1 && p (s.1, s.2.1)) =
                sub.2.filter (fun s => s.1 && p (s.1, s.2.1)) := by
              rw [List.filter_cons]; simp
            rw [← hfl]; exact hBudgetA
          have hBB' : (sub.2.filter fun s => !s.1 && p (s.1, s.2.1)).length ≤ b - 1 := by
            have hfl : ((false, phase, sym) :: sub.2).filter (fun s => !s.1 && p (s.1, s.2.1)) =
                (false, phase, sym) :: sub.2.filter (fun s => !s.1 && p (s.1, s.2.1)) := by
              rw [List.filter_cons]; simp [hflag]
            rw [hfl, List.length_cons] at hBudgetB
            omega
          have hrec := ih sym nextPhase nextP1 nextB a (b - 1) (pref ++ [sym])
            (mPref ++ [p (false, phase)])
            (by simp [hmLen]) hTNext hMNext hphNext hP1Next
            (fun s hs => hAlice s (List.mem_cons_of_mem _ hs))
            (fun s hs => hBob s (List.mem_cons_of_mem _ hs)) hBA' hBB'
          constructor
          · simp only [FeedbackProto.IsPathABBudget, hE]
            exact ⟨hb1, hrec.1, fun σ hne => hoff σ hne⟩
          · simp only [FeedbackProto.execFrom, hE]
            exact hrec.2

private theorem alice_sparse_impossibility {n b : Nat} {Sigma : Type}
    [Fintype Sigma] [DecidableEq Sigma]
    (hn : 13 ≤ n) (hsigma : 1 ≤ Fintype.card Sigma)
    (π : FeedbackProto (Assignment n) (Assignment n) Sigma (Fin n))
    (hb : 1 ≤ b) (hdepth : π.depth ≤ 5 * b)
    (hcube : ((2 * Fintype.card Sigma) ^ (2 * b)) ^ 3 < 2 ^ n)
    (hmaj : (Finset.univ.filter fun p : Assignment n × Assignment n =>
        p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
        (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).1 ≤ b).card * 2 ≥
      (parityZeroSet n).card * (parityOneSet n).card) :
    ¬ π.SolvesRelDespite (kwParGame n) b b := by
  intro hsolv
  obtain ⟨x₀, x₁, y₀, y₁, hx₀, hx₁, hy₀, hy₁, _, _,
      htrace_eq, hcntA, hdisj1, hdisj2⟩ :=
    lemma_3_2_alice hn hsigma π hcube hmaj
  let res := walkAttack b x₀ x₁ y₀ y₁ π 1 (2 * b) b
  let T := res.2.map (fun s => s.2.2)
  have hrng : ∀ s ∈ res.2, 1 ≤ s.2.1 ∧ s.2.1 ≤ 4 :=
    walkAttack_steps_phase_range b x₀ x₁ y₀ y₁ π 1 (2 * b) b ⟨by omega, by omega⟩
  have hbnds := walkAttack_cntB2_cntB3_bounds b x₀ x₁ y₀ y₁ hb π 1 (2 * b) b
    ⟨by omega, by omega⟩ (fun h => by omega) (fun h => by omega)
  have hb2_le : cntB2 res.2 ≤ b := (hbnds.1 rfl).1
  have hb3_le : cntB3 res.2 ≤ b := (hbnds.1 rfl).2
  have ha1_le : cntA1 res.2 ≤ b := by
    dsimp only [res]
    rw [walkAttack_cntA1_eq b x₀ x₁ y₀ y₁ π (2 * b) b (by omega)]
    exact hcntA
  have hP1Agree : (1 : Nat) = 1 → 1 ≤ 2 * b ∧
      (π.recvTrace (noNoise Sigma) x₀ y₀).take (2 * b) =
        (π.recvTrace (noNoise Sigma) x₀ y₁).take (2 * b) :=
    fun _ => ⟨by omega, htrace_eq⟩
  by_cases hep4 : res.2.any (fun s => s.2.1 == 4) = true
  · have hep4_bnds := walkAttack_enteredP4_budget b x₀ x₁ y₀ y₁ hb π 1 (2 * b) b
      ⟨by omega, by omega⟩ (fun _ => by omega) (fun h => by omega) (fun h => by omega) hep4
    have hlen_le := walkAttack_steps_length_le_depth b x₀ x₁ y₀ y₁ π 1 (2 * b) b
    have ha234_le : cntA234 res.2 ≤ b := by
      have h1 := hep4_bnds.1 rfl
      dsimp only [res] at h1 ⊢
      omega
    let p0 : Bool × Nat → Bool := fun s => (s.1 && (s.2 != 1)) || (!s.1 && (s.2 == 3))
    let mask0 := res.2.map (fun s => p0 (s.1, s.2.1))
    have hsim0 := walkAttack_sim_and_budget b x₀ x₁ y₀ y₁ π x₀ y₀ p0 false T mask0 1 (2 * b) b b b [] []
      rfl rfl rfl ⟨by omega, by omega⟩ hP1Agree
      (fun s _ hs hfl => by
        simp only [p0, hs, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
          bne_eq_false_iff_eq] at hfl
        exact ⟨fun _ => rfl, fun h => absurd hfl h⟩)
      (fun s _ hs hfl => by
        simp only [p0, hs, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
          beq_eq_false_iff_ne] at hfl
        exact ⟨fun h => absurd h hfl, fun _ => Or.inl rfl⟩)
      (by
        have heq : (res.2.filter fun s => s.1 && p0 (s.1, s.2.1)).length = cntA234 res.2 := by
          dsimp only [cntA234]; congr 2; funext s; cases hs1 : s.1 <;> simp [p0, hs1]
        dsimp only [res] at heq ha234_le; omega)
      (by
        have heq : (res.2.filter fun s => !s.1 && p0 (s.1, s.2.1)).length = cntB3 res.2 := by
          dsimp only [cntB3]; congr 2; funext s; cases hs1 : s.1 <;> simp [p0, hs1]
        dsimp only [res] at heq hb3_le; omega)
    let p1 : Bool × Nat → Bool := fun s => (s.1 && (s.2 == 1)) || (!s.1 && (s.2 == 3))
    let mask1 := res.2.map (fun s => p1 (s.1, s.2.1))
    have hsim1 := walkAttack_sim_and_budget b x₀ x₁ y₀ y₁ π x₁ y₀ p1 false T mask1 1 (2 * b) b b b [] []
      rfl rfl rfl ⟨by omega, by omega⟩ hP1Agree
      (fun s _ hs hfl => by
        simp only [p1, hs, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
          beq_eq_false_iff_ne] at hfl
        exact ⟨fun h => absurd h hfl, fun _ => rfl⟩)
      (fun s _ hs hfl => by
        simp only [p1, hs, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
          beq_eq_false_iff_ne] at hfl
        exact ⟨fun h => absurd h hfl, fun _ => Or.inl rfl⟩)
      (by
        have heq : (res.2.filter fun s => s.1 && p1 (s.1, s.2.1)).length = cntA1 res.2 := by
          dsimp only [cntA1]; congr 2; funext s; cases hs1 : s.1 <;> simp [p1, hs1]
        dsimp only [res] at heq ha1_le; omega)
      (by
        have heq : (res.2.filter fun s => !s.1 && p1 (s.1, s.2.1)).length = cntB3 res.2 := by
          dsimp only [cntB3]; congr 2; funext s; cases hs1 : s.1 <;> simp [p1, hs1]
        dsimp only [res] at heq hb3_le; omega)
    have hr0 := hsolv x₀ y₀ (pathOnlyNoise T mask0) hsim0.1
    have hr1 := hsolv x₁ y₀ (pathOnlyNoise T mask1) hsim1.1
    dsimp only [FeedbackProto.run, kwParGame] at hr0 hr1
    rw [hsim0.2] at hr0; rw [hsim1.2] at hr1
    exact hdisj2 res.1 ⟨⟨hx₁, hy₀, hr1 hx₁ hy₀⟩, ⟨hx₀, hy₀, hr0 hx₀ hy₀⟩⟩
  · have hno4 : ∀ s ∈ res.2, s.2.1 ≠ 4 := by
      intro s hs h4
      apply hep4
      rw [List.any_eq_true]
      exact ⟨s, hs, by simp [h4]⟩
    let pA0 : Bool × Nat → Bool := fun s => (s.1 && (s.2 == 1)) || (!s.1 && (s.2 == 3))
    let maskA0 := res.2.map (fun s => pA0 (s.1, s.2.1))
    have hsim0 := walkAttack_sim_and_budget b x₀ x₁ y₀ y₁ π x₁ y₀ pA0 false T maskA0 1 (2 * b) b b b [] []
      rfl rfl rfl ⟨by omega, by omega⟩ hP1Agree
      (fun s _ hs hfl => by
        simp only [pA0, hs, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
          beq_eq_false_iff_ne] at hfl
        exact ⟨fun h => absurd h hfl, fun _ => rfl⟩)
      (fun s _ hs hfl => by
        simp only [pA0, hs, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
          beq_eq_false_iff_ne] at hfl
        exact ⟨fun h => absurd h hfl, fun _ => Or.inl rfl⟩)
      (by
        have heq : (res.2.filter fun s => s.1 && pA0 (s.1, s.2.1)).length = cntA1 res.2 := by
          dsimp only [cntA1]; congr 2; funext s; cases hs1 : s.1 <;> simp [pA0, hs1]
        dsimp only [res] at heq ha1_le; omega)
      (by
        have heq : (res.2.filter fun s => !s.1 && pA0 (s.1, s.2.1)).length = cntB3 res.2 := by
          dsimp only [cntB3]; congr 2; funext s; cases hs1 : s.1 <;> simp [pA0, hs1]
        dsimp only [res] at heq hb3_le; omega)
    let pA1 : Bool × Nat → Bool := fun s => (s.1 && (s.2 == 1)) || (!s.1 && (s.2 == 2))
    let maskA1 := res.2.map (fun s => pA1 (s.1, s.2.1))
    have hsim1 := walkAttack_sim_and_budget b x₀ x₁ y₀ y₁ π x₁ y₁ pA1 true T maskA1 1 (2 * b) b b b [] []
      rfl rfl rfl ⟨by omega, by omega⟩ hP1Agree
      (fun s _ hs hfl => by
        simp only [pA1, hs, Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false,
          beq_eq_false_iff_ne] at hfl
        exact ⟨fun h => absurd h hfl, fun _ => rfl⟩)
      (fun s hsm hs hfl => by
        simp only [pA1, hs, Bool.false_and, Bool.not_false, Bool.true_and, Bool.false_or,
          beq_eq_false_iff_ne] at hfl
        constructor
        · intro _; rfl
        · intro hs3
          have hs4 := hno4 s hsm
          have hsr := hrng s hsm
          have hs1 : s.2.1 = 1 := by omega
          exact Or.inr ⟨hs1, rfl, rfl⟩)
      (by
        have heq : (res.2.filter fun s => s.1 && pA1 (s.1, s.2.1)).length = cntA1 res.2 := by
          dsimp only [cntA1]; congr 2; funext s; cases hs1 : s.1 <;> simp [pA1, hs1]
        dsimp only [res] at heq ha1_le; omega)
      (by
        have heq : (res.2.filter fun s => !s.1 && pA1 (s.1, s.2.1)).length = cntB2 res.2 := by
          dsimp only [cntB2]; congr 2; funext s; cases hs1 : s.1 <;> simp [pA1, hs1]
        dsimp only [res] at heq hb2_le; omega)
    have hr0 := hsolv x₁ y₀ (pathOnlyNoise T maskA0) hsim0.1
    have hr1 := hsolv x₁ y₁ (pathOnlyNoise T maskA1) hsim1.1
    dsimp only [FeedbackProto.run, kwParGame] at hr0 hr1
    rw [hsim0.2] at hr0; rw [hsim1.2] at hr1
    exact hdisj1 res.1 ⟨⟨hx₁, hy₀, hr0 hx₁ hy₀⟩, ⟨hx₁, hy₁, hr1 hx₁ hy₁⟩⟩

private def flipZeroBit {n : Nat} (hn : 0 < n) (v : Assignment n) : Assignment n :=
  Function.update v ⟨0, hn⟩ (!(v ⟨0, hn⟩))

private theorem flipZeroBit_involutive {n : Nat} (hn : 0 < n) (v : Assignment n) :
    flipZeroBit hn (flipZeroBit hn v) = v := by
  ext i
  by_cases hi : i = ⟨0, hn⟩
  · subst hi; simp [flipZeroBit]
  · simp [flipZeroBit, hi]

private theorem vecParity_flipZeroBit {n : Nat} (hn : 0 < n) (v : Assignment n) :
    vecParity (flipZeroBit hn v) = !(vecParity v) :=
  vecParity_flipZero hn v

private theorem kwParRel_flipZeroBit_swap {n : Nat} (hn : 0 < n) (x y : Assignment n) (i : Fin n) :
    kwParRel n (flipZeroBit hn y) (flipZeroBit hn x) i ↔ kwParRel n x y i := by
  simp only [kwParRel, vecParity_flipZeroBit hn]
  constructor
  · rintro ⟨hy, hx, hne⟩
    have hy' : vecParity y = true := by cases h : vecParity y <;> simp_all
    have hx' : vecParity x = false := by cases h : vecParity x <;> simp_all
    refine ⟨hx', hy', ?_⟩
    dsimp only [flipZeroBit] at hne
    by_cases h0 : i = ⟨0, hn⟩
    · subst h0
      simp only [Function.update_self] at hne
      cases hx0 : x ⟨0, hn⟩ <;> cases hy0 : y ⟨0, hn⟩ <;> simp_all
    · simp only [Function.update_of_ne h0] at hne; exact Ne.symm hne
  · rintro ⟨hx, hy, hne⟩
    refine ⟨by simp [hy], by simp [hx], ?_⟩
    dsimp only [flipZeroBit]
    by_cases h0 : i = ⟨0, hn⟩
    · subst h0
      simp only [Function.update_self]
      cases hx0 : x ⟨0, hn⟩ <;> cases hy0 : y ⟨0, hn⟩ <;> simp_all
    · simp only [Function.update_of_ne h0]; exact Ne.symm hne

private theorem countSpeakersPrefix_swapParties {X Y Sigma Out : Type} :
    ∀ (π : FeedbackProto X Y Sigma Out) (t : List Sigma),
      (π.swapParties.countSpeakersPrefix t).1 = (π.countSpeakersPrefix t).2 := by
  intro π t
  induction π generalizing t with
  | leaf _ => cases t <;> rfl
  | alice _ next ih =>
      cases t with
      | nil => rfl
      | cons σ rest =>
          dsimp only [FeedbackProto.swapParties, FeedbackProto.countSpeakersPrefix]
          rw [ih σ rest]
  | bob _ next ih =>
      cases t with
      | nil => rfl
      | cons σ rest =>
          dsimp only [FeedbackProto.swapParties, FeedbackProto.countSpeakersPrefix]
          rw [ih σ rest]

private theorem countSpeakersPrefix_mapInputs {X Y X' Y' Sigma Out : Type}
    (fX : X' → X) (fY : Y' → Y) :
    ∀ (π : FeedbackProto X Y Sigma Out) (t : List Sigma),
      (π.mapInputs fX fY).countSpeakersPrefix t = π.countSpeakersPrefix t := by
  intro π t
  induction π generalizing t with
  | leaf _ => cases t <;> rfl
  | alice _ next ih =>
      cases t with
      | nil => rfl
      | cons σ rest =>
          dsimp only [FeedbackProto.mapInputs, FeedbackProto.countSpeakersPrefix]
          rw [ih σ rest]
  | bob _ next ih =>
      cases t with
      | nil => rfl
      | cons σ rest =>
          dsimp only [FeedbackProto.mapInputs, FeedbackProto.countSpeakersPrefix]
          rw [ih σ rest]

/-- **`Lemma 3.2` (Bob-sparse symmetric version via party swap + `flipZeroBit`).** -/
theorem lemma_3_2_bob {n b : Nat} {Sigma Out : Type} [Fintype Sigma] [DecidableEq Sigma]
    (hn : 13 ≤ n) (hsigma : 1 ≤ Fintype.card Sigma)
    (π : FeedbackProto (Assignment n) (Assignment n) Sigma Out)
    (hcube : ((2 * Fintype.card Sigma) ^ (2 * b)) ^ 3 < 2 ^ n)
    (hmaj : (Finset.univ.filter fun p : Assignment n × Assignment n =>
        p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
        (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).2 ≤ b).card * 2 ≥
      (parityZeroSet n).card * (parityOneSet n).card) :
    ∃ x₀ x₁ y₀ y₁ : Assignment n,
      vecParity x₀ = false ∧ vecParity x₁ = false ∧ vecParity y₀ = true ∧ vecParity y₁ = true ∧
      x₀ ≠ x₁ ∧ y₀ ≠ y₁ ∧
      (π.recvTrace (noNoise Sigma) x₀ y₀).take (2 * b) =
        (π.recvTrace (noNoise Sigma) x₁ y₀).take (2 * b) ∧
      (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) x₀ y₀).take (2 * b))).2 ≤ b ∧
      (∀ i : Fin n, ¬(kwParRel n x₀ y₁ i ∧ kwParRel n x₁ y₁ i)) ∧
      (∀ i : Fin n, ¬(kwParRel n x₀ y₁ i ∧ kwParRel n x₀ y₀ i)) := by
  have hnpos : 0 < n := by omega
  let φ := flipZeroBit hnpos
  let π' := π.swapParties.mapInputs φ φ
  have hmaj' : (Finset.univ.filter fun p : Assignment n × Assignment n =>
      p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
      (π'.countSpeakersPrefix ((π'.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).1 ≤ b).card * 2 ≥
      (parityZeroSet n).card * (parityOneSet n).card := by
    have heqCard : (Finset.univ.filter fun p : Assignment n × Assignment n =>
        p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
        (π'.countSpeakersPrefix ((π'.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).1 ≤ b).card =
        (Finset.univ.filter fun p : Assignment n × Assignment n =>
        p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
        (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).2 ≤ b).card := by
      refine Finset.card_bij (fun p _ => (φ p.2, φ p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        rcases hp with ⟨hp1, hp2, hcnt⟩
        have hx0 : vecParity (φ p.2) = false := by
          simp only [parityOneSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
          simp [φ, vecParity_flipZeroBit hnpos, hp2]
        have hy0 : vecParity (φ p.1) = true := by
          simp only [parityZeroSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.not_eq_true'] at hp1
          simp [φ, vecParity_flipZeroBit hnpos, hp1]
        refine ⟨by simp [parityZeroSet, hx0], by simp [parityOneSet, hy0], ?_⟩
        have htr : π'.recvTrace (noNoise Sigma) p.1 p.2 =
            π.recvTrace (noNoise Sigma) (φ p.2) (φ p.1) := by
          dsimp only [π', FeedbackProto.recvTrace]
          rw [FeedbackProto.execFrom_mapInputs]
          exact (π.execFrom_swapParties (noNoise Sigma) (φ p.2) (φ p.1) []).2.1
        rw [htr] at hcnt
        dsimp only [π'] at hcnt
        rw [countSpeakersPrefix_mapInputs, countSpeakersPrefix_swapParties] at hcnt
        exact hcnt
      · intro p₁ _ p₂ _ h
        obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
        have h1' := congrArg φ h1
        have h2' := congrArg φ h2
        dsimp only [φ] at h1' h2'
        rw [flipZeroBit_involutive, flipZeroBit_involutive] at h1' h2'
        exact Prod.ext h2' h1'
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        rcases hq with ⟨hq1, hq2, hcnt⟩
        refine ⟨(φ q.2, φ q.1), ?_, by
          dsimp only [φ]
          exact Prod.ext (flipZeroBit_involutive hnpos _) (flipZeroBit_involutive hnpos _)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hp1 : vecParity (φ q.2) = false := by
          simp only [parityOneSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq2
          simp [φ, vecParity_flipZeroBit hnpos, hq2]
        have hp2 : vecParity (φ q.1) = true := by
          simp only [parityZeroSet, Finset.mem_filter, Finset.mem_univ, true_and,
            Bool.not_eq_true'] at hq1
          simp [φ, vecParity_flipZeroBit hnpos, hq1]
        refine ⟨by simp [parityZeroSet, hp1], by simp [parityOneSet, hp2], ?_⟩
        have htr : π'.recvTrace (noNoise Sigma) (φ q.2) (φ q.1) =
            π.recvTrace (noNoise Sigma) q.1 q.2 := by
          dsimp only [π', FeedbackProto.recvTrace]
          rw [FeedbackProto.execFrom_mapInputs]
          dsimp only [φ]
          rw [flipZeroBit_involutive, flipZeroBit_involutive]
          exact (π.execFrom_swapParties (noNoise Sigma) q.1 q.2 []).2.1
        rw [htr]
        dsimp only [π']
        rw [countSpeakersPrefix_mapInputs, countSpeakersPrefix_swapParties]
        exact hcnt
    rw [heqCard]
    exact hmaj
  obtain ⟨y'₀, y'₁, x'₀, x'₁, hy'₀, hy'₁, hx'₀, hx'₁, hyne, hxne, htr, hcnt, hd1, hd2⟩ :=
    lemma_3_2_alice hn hsigma π' hcube hmaj'
  refine ⟨φ x'₀, φ x'₁, φ y'₀, φ y'₁, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [φ, vecParity_flipZeroBit hnpos, hx'₀]
  · simp [φ, vecParity_flipZeroBit hnpos, hx'₁]
  · simp [φ, vecParity_flipZeroBit hnpos, hy'₀]
  · simp [φ, vecParity_flipZeroBit hnpos, hy'₁]
  · intro h; apply hxne; have := congrArg φ h
    dsimp only [φ] at this; rwa [flipZeroBit_involutive, flipZeroBit_involutive] at this
  · intro h; apply hyne; have := congrArg φ h
    dsimp only [φ] at this; rwa [flipZeroBit_involutive, flipZeroBit_involutive] at this
  · have htr0 : π'.recvTrace (noNoise Sigma) y'₀ x'₀ =
        π.recvTrace (noNoise Sigma) (φ x'₀) (φ y'₀) := by
      dsimp only [π', FeedbackProto.recvTrace]
      rw [FeedbackProto.execFrom_mapInputs]
      exact (π.execFrom_swapParties (noNoise Sigma) (φ x'₀) (φ y'₀) []).2.1
    have htr1 : π'.recvTrace (noNoise Sigma) y'₀ x'₁ =
        π.recvTrace (noNoise Sigma) (φ x'₁) (φ y'₀) := by
      dsimp only [π', FeedbackProto.recvTrace]
      rw [FeedbackProto.execFrom_mapInputs]
      exact (π.execFrom_swapParties (noNoise Sigma) (φ x'₁) (φ y'₀) []).2.1
    rw [← htr0, ← htr1]; exact htr
  · have htr0 : π'.recvTrace (noNoise Sigma) y'₀ x'₀ =
        π.recvTrace (noNoise Sigma) (φ x'₀) (φ y'₀) := by
      dsimp only [π', FeedbackProto.recvTrace]
      rw [FeedbackProto.execFrom_mapInputs]
      exact (π.execFrom_swapParties (noNoise Sigma) (φ x'₀) (φ y'₀) []).2.1
    rw [← htr0]
    dsimp only [π'] at hcnt
    rw [countSpeakersPrefix_mapInputs, countSpeakersPrefix_swapParties] at hcnt
    exact hcnt
  · intro i ⟨ha, hb⟩
    dsimp only [φ] at ha hb
    rw [← kwParRel_flipZeroBit_swap hnpos, flipZeroBit_involutive, flipZeroBit_involutive] at ha hb
    exact hd1 i ⟨ha, hb⟩
  · intro i ⟨ha, hb⟩
    dsimp only [φ] at ha hb
    rw [← kwParRel_flipZeroBit_swap hnpos, flipZeroBit_involutive, flipZeroBit_involutive] at ha hb
    exact hd2 i ⟨ha, hb⟩

private theorem kwParGame_flipZeroBit_swap {n : Nat} (hn : 0 < n) (x y : Assignment n) (i : Fin n) :
    kwParGame n (flipZeroBit hn y) (flipZeroBit hn x) i ↔ kwParGame n x y i := by
  simp only [kwParGame, vecParity_flipZeroBit hn]
  constructor
  · intro h hx hy
    have hxy := h (by simp [hy]) (by simp [hx])
    dsimp only [flipZeroBit] at hxy
    by_cases h0 : i = ⟨0, hn⟩
    · subst h0; simp only [Function.update_self] at hxy
      cases hx0 : x ⟨0, hn⟩ <;> cases hy0 : y ⟨0, hn⟩ <;> simp_all
    · simp only [Function.update_of_ne h0] at hxy; exact Ne.symm hxy
  · intro h hy hx
    have hxy := h (by cases hpx : vecParity x <;> simp_all) (by cases hpy : vecParity y <;> simp_all)
    dsimp only [flipZeroBit]
    by_cases h0 : i = ⟨0, hn⟩
    · subst h0; simp only [Function.update_self]
      cases hx0 : x ⟨0, hn⟩ <;> cases hy0 : y ⟨0, hn⟩ <;> simp_all
    · simp only [Function.update_of_ne h0]; exact Ne.symm hxy

private theorem no_zero_one_depth_kwPar {n : Nat} {Sigma : Type}
    [Fintype Sigma] [DecidableEq Sigma] (hn : 2 ≤ n)
    (π : FeedbackProto (Assignment n) (Assignment n) Sigma (Fin n)) (hd : π.depth ≤ 1) :
    ¬ π.SolvesRelDespite (kwParGame n) 0 0 := by
  have vecParity_single : ∀ q : Fin n, vecParity (fun k => decide (k = q)) = true := by
    intro q
    dsimp only [vecParity]
    have hmem : q ∈ List.finRange n := List.mem_finRange q
    have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
    suffices h : ∀ (l : List (Fin n)) (b : Bool), l.Nodup →
        l.foldl (fun acc k => xor acc (decide (k = q))) b = xor b (decide (q ∈ l)) by
      simpa [hmem] using h (List.finRange n) false hnodup
    intro l
    induction l with
    | nil => intro b _; simp
    | cons a t ih =>
        intro b hn'
        rw [List.nodup_cons] at hn'
        rw [List.foldl_cons, ih _ hn'.2]
        by_cases ha : a = q
        · subst ha; simp [hn'.1, Bool.xor_true]
        · have hfalse : decide (a = q) = false := decide_eq_false ha
          simp [hfalse, Ne.symm ha]
  have vecParity_zero : vecParity (fun _ : Fin n => false) = false := by
    dsimp only [vecParity]
    suffices h : ∀ (l : List (Fin n)) (b : Bool), l.foldl (fun acc _ => xor acc false) b = b by
      exact h (List.finRange n) false
    intro l; induction l with
    | nil => intro b; rfl
    | cons _ t ih =>
        intro b
        dsimp only [List.foldl]
        rw [Bool.xor_false]
        exact ih b
  intro hsolv
  have htriv : ∀ a b, π.IsPathABBudget (noNoise Sigma) a b [] := by
    intro a b
    clear hsolv hd
    suffices h : ∀ (p : FeedbackProto (Assignment n) (Assignment n) Sigma (Fin n))
        (hist : List Sigma), p.IsPathABBudget (noNoise Sigma) a b hist from h π []
    intro p; induction p with
    | leaf _ => intro _; trivial
    | alice _ _ ih => intro hist; simp [FeedbackProto.IsPathABBudget, noNoise, ih]
    | bob _ _ ih => intro hist; simp [FeedbackProto.IsPathABBudget, noNoise, ih]
  cases hπ : π with
  | leaf out =>
      let j : Fin n := ⟨if out.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hne : j ≠ out := by
        intro h; have := congrArg Fin.val h; dsimp [j] at this; split_ifs at this <;> omega
      let x : Assignment n := fun _ => false
      let y : Assignment n := fun k => decide (k = j)
      have hxpar : vecParity x = false := vecParity_zero
      have hpar : vecParity y = true := vecParity_single j
      have hkw := hsolv x y (noNoise Sigma) (htriv 0 0)
      rw [hπ] at hkw
      dsimp only [FeedbackProto.run, FeedbackProto.execFrom, kwParGame] at hkw
      exact hkw hxpar hpar (by simp [x, y, hne.symm])
  | alice send next =>
      have hsub : ∀ σ, (next σ).depth = 0 := by
        intro σ
        have h1 : (next σ).depth ≤ Finset.univ.sup (fun σ' => (next σ').depth) :=
          Finset.le_sup (f := fun σ' => (next σ').depth) (Finset.mem_univ σ)
        rw [hπ] at hd; dsimp [FeedbackProto.depth] at hd; omega
      let x : Assignment n := fun _ => false
      have hleaf : ∃ out : Fin n, next (send x) = .leaf out := by
        cases hnx : next (send x) with
        | leaf out => exact ⟨out, rfl⟩
        | alice _ _ => have := hsub (send x); rw [hnx] at this; simp [FeedbackProto.depth] at this
        | bob _ _ => have := hsub (send x); rw [hnx] at this; simp [FeedbackProto.depth] at this
      obtain ⟨out, hout⟩ := hleaf
      let j : Fin n := ⟨if out.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
      have hne : j ≠ out := by
        intro h; have := congrArg Fin.val h; dsimp [j] at this; split_ifs at this <;> omega
      let y : Assignment n := fun k => decide (k = j)
      have hxpar : vecParity x = false := vecParity_zero
      have hypar : vecParity y = true := vecParity_single j
      have hkw := hsolv x y (noNoise Sigma) (htriv 0 0)
      rw [hπ] at hkw
      simp only [FeedbackProto.run, FeedbackProto.execFrom, noNoise, hout, kwParGame] at hkw
      exact hkw hxpar hypar (by simp [x, y, hne.symm])
  | bob send next =>
      have hsub : ∀ σ, (next σ).depth = 0 := by
        intro σ
        have h1 : (next σ).depth ≤ Finset.univ.sup (fun σ' => (next σ').depth) :=
          Finset.le_sup (f := fun σ' => (next σ').depth) (Finset.mem_univ σ)
        rw [hπ] at hd; dsimp [FeedbackProto.depth] at hd; omega
      let q0 : Fin n := ⟨0, by omega⟩
      let y : Assignment n := fun k => decide (k = q0)
      have hypar : vecParity y = true := vecParity_single q0
      have hleaf : ∃ out : Fin n, next (send y) = .leaf out := by
        cases hnx : next (send y) with
        | leaf out => exact ⟨out, rfl⟩
        | alice _ _ => have := hsub (send y); rw [hnx] at this; simp [FeedbackProto.depth] at this
        | bob _ _ => have := hsub (send y); rw [hnx] at this; simp [FeedbackProto.depth] at this
      obtain ⟨out, hout⟩ := hleaf
      let j : Fin n := ⟨if out.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
      let x : Assignment n :=
        if out.1 = 0 then (fun k => decide (k = q0 || k = j)) else fun _ => false
      have hxpar : vecParity x = false := by
        by_cases h0 : out.1 = 0
        · have hjne : j ≠ q0 := by
            intro h; have := congrArg Fin.val h; dsimp [j, q0] at this; simp [h0] at this
          have hxor : x = vecXor (fun k => decide (k = q0)) (fun k => decide (k = j)) := by
            funext k
            simp only [x, h0, ↓reduceIte, vecXor]
            by_cases hk0 : k = q0 <;> by_cases hkj : k = j
            · exact absurd (hkj.symm.trans hk0) hjne
            · subst hk0; simp [hkj, hjne.symm]
            · subst hkj; simp [hk0, hjne]
            · simp [hk0, hkj]
          rw [hxor, vecParity_xor, vecParity_single q0, vecParity_single j]
          rfl
        · simp [x, h0, vecParity_zero]
      have hxy : x out = y out := by
        by_cases h0 : out.1 = 0
        · have houtq : out = q0 := Fin.ext h0
          have hx : x q0 = true := by dsimp only [x]; simp only [h0, ↓reduceIte]; simp
          have hy : y q0 = true := by simp [y]
          rw [houtq, hx, hy]
        · have houtne : out ≠ q0 := fun h => h0 (congrArg Fin.val h)
          dsimp only [x, y]
          simp only [h0, Bool.false_eq_true, ↓reduceIte]
          exact (decide_eq_false houtne).symm
      have hkw := hsolv x y (noNoise Sigma) (htriv 0 0)
      rw [hπ] at hkw
      simp only [FeedbackProto.run, FeedbackProto.execFrom, noNoise, hout, kwParGame] at hkw
      exact hkw hxpar hypar hxy

/-- **`Theorem 3.4` (`1/5` Interactive `KW_par` Impossibility, general `b = ⌈|π|/5⌉` form):**
For `n ≥ 13` and any feedback protocol `π` over finite `Sigma` (`|Σ| ≥ 1`) with
`((2 * |Σ|)^(2 * b))^3 < 2^n` where `b := (π.depth + 4) / 5`, `π` cannot solve `KW_par`
despite `(b, b)`-corruptions. -/
theorem begy_theorem_3_4_general {n : Nat} {Sigma : Type} [Fintype Sigma] [DecidableEq Sigma]
    (hn : 13 ≤ n) (hsigma : 1 ≤ Fintype.card Sigma)
    (π : FeedbackProto (Assignment n) (Assignment n) Sigma (Fin n))
    (hcube : ((2 * Fintype.card Sigma) ^ (2 * ((π.depth + 4) / 5))) ^ 3 < 2 ^ n) :
    ¬ π.SolvesRelDespite (kwParGame n) ((π.depth + 4) / 5) ((π.depth + 4) / 5) := by
  by_cases hd1 : π.depth ≤ 1
  · have hb0 : (π.depth + 4) / 5 = 0 ∨ (π.depth + 4) / 5 = 1 := by omega
    rcases hb0 with hb0 | hb1
    · rw [hb0]; exact no_zero_one_depth_kwPar (by omega) π hd1
    · intro hsolv
      rw [hb1] at hsolv
      apply no_zero_one_depth_kwPar (by omega) π hd1
      intro x y E hpath
      exact hsolv x y E (by
        clear hsolv hd1 hb1
        suffices h : ∀ (p : FeedbackProto (Assignment n) (Assignment n) Sigma (Fin n))
            (hist : List Sigma) (a₀ a₁ b₀ b₁ : Nat), a₀ ≤ a₁ → b₀ ≤ b₁ →
            p.IsPathABBudget E a₀ b₀ hist → p.IsPathABBudget E a₁ b₁ hist from
          h π [] 0 1 0 1 (by omega) (by omega) hpath
        intro p; induction p with
        | leaf _ => intro _ _ _ _ _ _ _ _; trivial
        | alice _ next ih =>
            intro hist a₀ a₁ b₀ b₁ ha hb hbudget
            cases hE : E hist with
            | none =>
                simp only [FeedbackProto.IsPathABBudget, hE] at hbudget ⊢
                exact fun σ => ih σ (hist ++ [σ]) a₀ a₁ b₀ b₁ ha hb (hbudget σ)
            | some σ' =>
                simp only [FeedbackProto.IsPathABBudget, hE] at hbudget ⊢
                refine ⟨by omega, ih σ' (hist ++ [σ']) (a₀ - 1) (a₁ - 1) b₀ b₁ (by omega) hb
                  hbudget.2.1, fun σ hs => ih σ (hist ++ [σ]) a₀ a₁ b₀ b₁ ha hb (hbudget.2.2 σ hs)⟩
        | bob _ next ih =>
            intro hist a₀ a₁ b₀ b₁ ha hb hbudget
            cases hE : E hist with
            | none =>
                simp only [FeedbackProto.IsPathABBudget, hE] at hbudget ⊢
                exact fun σ => ih σ (hist ++ [σ]) a₀ a₁ b₀ b₁ ha hb (hbudget σ)
            | some σ' =>
                simp only [FeedbackProto.IsPathABBudget, hE] at hbudget ⊢
                refine ⟨by omega, ih σ' (hist ++ [σ']) a₀ a₁ (b₀ - 1) (b₁ - 1) ha (by omega)
                  hbudget.2.1, fun σ hs => ih σ (hist ++ [σ]) a₀ a₁ b₀ b₁ ha hb (hbudget.2.2 σ hs)⟩)
  · let b := (π.depth + 4) / 5
    have hb : 1 ≤ b := by dsimp only [b]; omega
    have hdepth : π.depth ≤ 5 * b := by dsimp only [b]; omega
    by_cases hmaj : (Finset.univ.filter fun p : Assignment n × Assignment n =>
        p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
        (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).1 ≤ b).card * 2 ≥
        (parityZeroSet n).card * (parityOneSet n).card
    · exact alice_sparse_impossibility hn hsigma π hb hdepth hcube hmaj
    · intro hsolv
      have hnpos : 0 < n := by omega
      let S := Finset.univ.filter fun p : Assignment n × Assignment n =>
        p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n
      let S_A := Finset.univ.filter fun p : Assignment n × Assignment n =>
        p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
        (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).1 ≤ b
      let S_B := Finset.univ.filter fun p : Assignment n × Assignment n =>
        p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
        (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).2 ≤ b
      have hScard : S.card = (parityZeroSet n).card * (parityOneSet n).card := by
        have : S = parityZeroSet n ×ˢ parityOneSet n := by
          ext ⟨x, y⟩; simp [S]
        rw [this, Finset.card_product]
      have hsub : S \ S_A ⊆ S_B := by
        intro ⟨x, y⟩ hxy
        simp only [Finset.mem_sdiff, S, S_A, S_B, Finset.mem_filter, Finset.mem_univ,
          true_and] at hxy ⊢
        rcases hxy with ⟨⟨hx, hy⟩, hnot⟩
        have hgt : b < (π.countSpeakersPrefix ((π.recvTrace (noNoise Sigma) x y).take (2 * b))).1 := by
          by_contra hle; exact hnot ⟨hx, hy, Nat.not_lt.mp hle⟩
        have hsum := FeedbackProto.countSpeakersPrefix_sum_le π
          ((π.recvTrace (noNoise Sigma) x y).take (2 * b))
        have hlen : ((π.recvTrace (noNoise Sigma) x y).take (2 * b)).length ≤ 2 * b :=
          List.length_take_le _ _
        exact ⟨hx, hy, by omega⟩
      have hmajB : S_B.card * 2 ≥ (parityZeroSet n).card * (parityOneSet n).card := by
        have h1 : S_A.card * 2 < S.card := by
          dsimp only [S_A]
          rw [hScard]
          exact Nat.lt_of_not_ge hmaj
        have h2 : S_A ⊆ S := by
          intro p hp; simp only [S, S_A, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, hp.2.1⟩
        have h3 : (S \ S_A).card = S.card - S_A.card := Finset.card_sdiff_of_subset h2
        have h4 : (S \ S_A).card ≤ S_B.card := Finset.card_le_card hsub
        omega
      let φ := flipZeroBit hnpos
      let π' := π.swapParties.mapInputs φ φ
      have hdepth' : π'.depth ≤ 5 * b := by
        dsimp only [π']
        rw [FeedbackProto.depth_mapInputs, FeedbackProto.depth_swapParties]
        exact hdepth
      have hmaj' : (Finset.univ.filter fun p : Assignment n × Assignment n =>
          p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
          (π'.countSpeakersPrefix ((π'.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).1 ≤ b).card * 2 ≥
          (parityZeroSet n).card * (parityOneSet n).card := by
        have heqCard : (Finset.univ.filter fun p : Assignment n × Assignment n =>
            p.1 ∈ parityZeroSet n ∧ p.2 ∈ parityOneSet n ∧
            (π'.countSpeakersPrefix ((π'.recvTrace (noNoise Sigma) p.1 p.2).take (2 * b))).1 ≤ b).card =
            S_B.card := by
          refine Finset.card_bij (fun p _ => (φ p.2, φ p.1)) ?_ ?_ ?_
          · intro p hp
            simp only [S_B, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
            rcases hp with ⟨hp1, hp2, hcnt⟩
            have hx0 : vecParity (φ p.2) = false := by
              simp only [parityOneSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp2
              simp [φ, vecParity_flipZeroBit hnpos, hp2]
            have hy0 : vecParity (φ p.1) = true := by
              simp only [parityZeroSet, Finset.mem_filter, Finset.mem_univ, true_and,
                Bool.not_eq_true'] at hp1
              simp [φ, vecParity_flipZeroBit hnpos, hp1]
            refine ⟨by simp [parityZeroSet, hx0], by simp [parityOneSet, hy0], ?_⟩
            have htr : π'.recvTrace (noNoise Sigma) p.1 p.2 =
                π.recvTrace (noNoise Sigma) (φ p.2) (φ p.1) := by
              dsimp only [π', FeedbackProto.recvTrace]
              rw [FeedbackProto.execFrom_mapInputs]
              exact (π.execFrom_swapParties (noNoise Sigma) (φ p.2) (φ p.1) []).2.1
            rw [htr] at hcnt
            dsimp only [π'] at hcnt
            rw [countSpeakersPrefix_mapInputs, countSpeakersPrefix_swapParties] at hcnt
            exact hcnt
          · intro p₁ _ p₂ _ h
            obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
            have h1' := congrArg φ h1; have h2' := congrArg φ h2
            dsimp only [φ] at h1' h2'
            rw [flipZeroBit_involutive, flipZeroBit_involutive] at h1' h2'
            exact Prod.ext h2' h1'
          · intro q hq
            simp only [S_B, Finset.mem_filter, Finset.mem_univ, true_and] at hq
            rcases hq with ⟨hq1, hq2, hcnt⟩
            refine ⟨(φ q.2, φ q.1), ?_, by
              dsimp only [φ]
              exact Prod.ext (flipZeroBit_involutive hnpos _) (flipZeroBit_involutive hnpos _)⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hp1 : vecParity (φ q.2) = false := by
              simp only [parityOneSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq2
              simp [φ, vecParity_flipZeroBit hnpos, hq2]
            have hp2 : vecParity (φ q.1) = true := by
              simp only [parityZeroSet, Finset.mem_filter, Finset.mem_univ, true_and,
                Bool.not_eq_true'] at hq1
              simp [φ, vecParity_flipZeroBit hnpos, hq1]
            refine ⟨by simp [parityZeroSet, hp1], by simp [parityOneSet, hp2], ?_⟩
            have htr : π'.recvTrace (noNoise Sigma) (φ q.2) (φ q.1) =
                π.recvTrace (noNoise Sigma) q.1 q.2 := by
              dsimp only [π', FeedbackProto.recvTrace]
              rw [FeedbackProto.execFrom_mapInputs]
              dsimp only [φ]
              rw [flipZeroBit_involutive, flipZeroBit_involutive]
              exact (π.execFrom_swapParties (noNoise Sigma) q.1 q.2 []).2.1
            rw [htr]
            dsimp only [π']
            rw [countSpeakersPrefix_mapInputs, countSpeakersPrefix_swapParties]
            exact hcnt
        rw [heqCard]
        exact hmajB
      apply alice_sparse_impossibility hn hsigma π' hb hdepth' hcube hmaj'
      intro y' x' E hpath
      have hpath0 : π.IsPathABBudget E b b [] := by
        have h1 := (FeedbackProto.isPathABBudget_mapInputs φ φ π.swapParties E b b []).mp hpath
        exact (FeedbackProto.isPathABBudget_swapParties π E b b []).mp h1
      have hkw := hsolv (φ x') (φ y') E hpath0
      dsimp only [π', FeedbackProto.run]
      rw [FeedbackProto.execFrom_mapInputs, (π.execFrom_swapParties E (φ x') (φ y') []).1]
      dsimp only [φ] at hkw ⊢
      exact (kwParGame_flipZeroBit_swap hnpos y' x' _).mp hkw

/-- **`Theorem 3.4` (`1/5` Interactive `KW_par` Impossibility, exact `5 ∣ |π|` form):**
When `5 ∣ π.depth`, `13 ≤ n`, and `(2 * |Σ|)^(6 * π.depth) < 2^(5 * n)`, `π` is not
`(π.depth / 5, π.depth / 5)`-resilient for `KW_par`. -/
theorem begy_theorem_3_4 {n : Nat} {Sigma : Type} [Fintype Sigma] [DecidableEq Sigma]
    (hn : 13 ≤ n) (hsigma : 1 ≤ Fintype.card Sigma)
    (π : FeedbackProto (Assignment n) (Assignment n) Sigma (Fin n))
    (hdiv5 : 5 ∣ π.depth)
    (hbound : (2 * Fintype.card Sigma) ^ (6 * π.depth) < 2 ^ (5 * n)) :
    ¬ π.SolvesRelDespite (kwParGame n) (π.depth / 5) (π.depth / 5) := by
  by_cases hz : π.depth = 0
  · rw [hz, Nat.zero_div]
    exact no_zero_one_depth_kwPar (by omega) π (by omega)
  · rcases hdiv5 with ⟨b, h5b⟩
    have hbpos : 1 ≤ b := by omega
    have hdiv_eq : π.depth / 5 = b := by rw [h5b, Nat.mul_div_right _ (by omega)]
    have hceil_eq : (π.depth + 4) / 5 = b := by omega
    have hpow5 : (((2 * Fintype.card Sigma) ^ (2 * b)) ^ 3) ^ 5 < (2 ^ n) ^ 5 := by
      calc (((2 * Fintype.card Sigma) ^ (2 * b)) ^ 3) ^ 5
          = (2 * Fintype.card Sigma) ^ (6 * (5 * b)) := by rw [← pow_mul, ← pow_mul]; ring_nf
        _ = (2 * Fintype.card Sigma) ^ (6 * π.depth) := by rw [← h5b]
        _ < 2 ^ (5 * n) := hbound
        _ = (2 ^ n) ^ 5 := by rw [← pow_mul, Nat.mul_comm n 5]
    have hcube : ((2 * Fintype.card Sigma) ^ (2 * b)) ^ 3 < 2 ^ n := by
      by_contra hle
      have hge : 2 ^ n ≤ ((2 * Fintype.card Sigma) ^ (2 * b)) ^ 3 := Nat.not_lt.mp hle
      have hge5 := Nat.pow_le_pow_left hge 5
      omega
    rw [hdiv_eq, ← hceil_eq]
    exact begy_theorem_3_4_general hn hsigma π (by rwa [hceil_eq])

/-- Execution-level `(1/5, 1/5)` impossibility corollary (`SolvesRelExecDespite`). -/
theorem begy_theorem_3_4_exec {n : Nat} {Sigma : Type} [Fintype Sigma] [DecidableEq Sigma]
    (hn : 13 ≤ n) (hsigma : 1 ≤ Fintype.card Sigma)
    (π : FeedbackProto (Assignment n) (Assignment n) Sigma (Fin n))
    (hdiv5 : 5 ∣ π.depth)
    (hbound : (2 * Fintype.card Sigma) ^ (6 * π.depth) < 2 ^ (5 * n)) :
    ¬ π.SolvesRelExecDespite (kwParGame n) (π.depth / 5) (π.depth / 5) :=
  fun h => begy_theorem_3_4 hn hsigma π hdiv5 hbound
    (FeedbackProto.solvesRelExecDespite_implies_solvesRelDespite h)

end PNP.BEGY19ParityKWConverseCore
