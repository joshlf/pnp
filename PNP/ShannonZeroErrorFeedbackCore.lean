/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AlonUnionSuperadditivityCore
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shannon (1956) Theorem 7 Zero-Error Feedback Capacity & Explicit Pentagon Feedback Separation

This module formalizes interactive zero-error feedback tree protocols over finite discrete
memoryless channels, proves Shannon's (1956) Theorem 7 characterization of zero-error feedback
capacity `Θ_FB(G)` (both the fractional output-cover converse upper bound and general constructive
bin-splitting achievability whenever `α(G) ≥ 2`), proves `Θ(G) ≤ Θ_FB(G)` unconditionally, and
certifies the strict pentagon feedback separation `Θ_FB(C_5) = 5 / 2 > √5 = Θ(C_5)` via both
Shannon's exact theorem and an explicit decidable `4`-round `M = 26 > 25` feedback protocol with
`416 = 26 × 16` collision-free input-noise transcripts.

## Main Results

1. **Channels, Feedback Decision Trees, and Zero-Error Feedback Capacity (`feedbackCap`):**
   - Defines `DMChannel X Y` with confusability graph `ch.confusabilityGraph : FinGraph X`.
   - Defines adaptive `T`-round decision trees `FeedbackTree X Y T`, decidable transcript
     compatibility `FeedbackTree.compatible`, zero-error `T`-round protocols
     `FeedbackProtocol ch T M`, decoder existence (`FeedbackProtocol.exists_decoder`), optimal
     message count `feedbackMaxMsgs ch T`, and asymptotic feedback capacity `feedbackCap ch`.
   - Proves that every non-feedback block code embeds as a history-independent feedback protocol,
     yielding `ch.confusabilityGraph.shannonCap ≤ feedbackCap ch` (`shannonCap_le_feedbackCap`).
2. **Shannon (1956) Theorem 7 Converse & General Constructive Achievability:**
   - **Fractional Cover Converse (`shannon56_thm7_converse_upper_bound`):** For every nonnegative
     output weighting `μ : Y → ℝ` satisfying `∀ x, 1 ≤ ∑_{y : canEmit x y} μ y`, every `T`-round
     zero-error protocol satisfies `(M : ℝ) ≤ (∑ y, μ y) ^ T`, hence `feedbackCap ch ≤ ∑ y, μ y`.
   - **Constructive Bin-Splitting Achievability (`shannon56_thm7_general_achievability`):**
     Whenever `ch` admits two non-confusable inputs (`α(G) ≥ 2`) and nonnegative integer input
     weights `q : X → ℕ` with total `D = ∑ x, q x > 0` and max output load
     `B = max_y ∑_{x : canEmit x y} q x` satisfying `1 ≤ B < D`, constructive dynamic-programming
     bin-splitting achieves `feedbackMaxMsgs ch (t + 1) ≥ D * (feedbackMaxMsgs ch t / B)` and
     `feedbackMaxMsgs ch r ≥ 2 ^ r`, proving `(D : ℝ) / (B : ℝ) ≤ feedbackCap ch`.
3. **Pentagon Channel `C_5`: `Θ(C_5) = √5`, Explicit `4`-Round `M = 26` (`416` Transcripts)
   Protocol, and `Θ_FB(C_5) = 5 / 2 > √5`:**
   - Constructs `pentagonChannel : DMChannel (Fin 5) (Fin 5)` with `canEmit x y ↔ y ∈ {x, x + 1}`.
   - Proves `pentagonGraph.shannonCap = Real.sqrt 5` via an explicit `3`-dimensional Lovász
     umbrella `OrthoRep` of value `√5` and a `5`-element independent set in `C_5^{⊠ 2}`.
   - Exhibits an explicit decidable `4`-round `M = 26` feedback protocol on `C_5`
     (`c5Feedback26Protocol`) together with its `416`-element input-noise transcript table
     (`c5Feedback26_416_transcripts_injective`), proving `26 ≤ feedbackMaxMsgs pentagonChannel 4`
     and `√5 < 26^{1/4} < 5 / 2 = Θ_FB(C_5)` (`shannon56_thm7_pentagon_feedback_separation`).

## Peer-Reviewed Literature References

- **Claude E. Shannon (1956):** *The zero error capacity of a noisy channel*,
  *IRE Transactions on Information Theory* 2(3):8–19, 1956, `doi:10.1109/TIT.1956.1056798`.
- **László Lovász (1979):** *On the Shannon capacity of a graph*,
  *IEEE Transactions on Information Theory* 25(1):1–7, 1979, `doi:10.1109/TIT.1979.1055985`.
- **Noga Alon (1998):** *The Shannon capacity of a union*,
  *Combinatorica* 18(3):301–310, 1998, `doi:10.1007/PL00009824`.

## External Formalization Credits (Not Duplicated)

This module builds strictly beyond and explicitly credits prior Lean 4 formalizations of Shannon
capacity and information theory in:
- `https://github.com/0thernes/zero-error-torus-frontier`
  (`HaemersParadox.lean`, `WorldRecords.lean`, `SeparationCalculus.lean`),
- `https://github.com/0thernes/coded-pir-mlwe-complexity-lab` (`ShannonCapacity.lean`),
- `https://github.com/google-deepmind/formal-papers`
  (`ShannonPower.lean`, `IndexCoding/{Basic,Generalized,MinRank,MAIS}.lean`,
  `Entropy/GraphEntropy/{Korner,AlonOrlitsky}.lean`,
  `Entropy/PolymatroidCone/AhlswedeKorner.lean`, `NetworkInformation/SlepianWolfMac.lean`),
- `https://github.com/facebookresearch/atlas-lean`
  (`CycleShannonBounds.lean`, `ShannonCapacityPentagon.lean`, `SlepianWolf.lean`), and
- `https://github.com/cslib-community/cslib-frontier` (`LovaszTheta.lean`, `ShannonCapacity.lean`).
-/

namespace PNP.ShannonZeroErrorFeedbackCore

open scoped BigOperators
open PNP.AlonUnionSuperadditivityCore

section ChannelsAndFeedbackProtocols

/-! ## Section 1: Discrete Memoryless Channels & Interactive Feedback Tree Protocols -/

/-- A finite discrete memoryless channel (support abstraction for zero-error coding):
each input `x : X` can emit any output `y : Y` with `canEmit x y = true`, and every input admits
at least one possible output. -/
structure DMChannel (X Y : Type*) where
  -- Channel transition support predicate.
  canEmit : X → Y → Bool
  -- Totality: every input symbol admits at least one possible output.
  total : ∀ x : X, ∃ y : Y, canEmit x y = true

/-- Confusability graph of a discrete memoryless channel `ch`: two distinct inputs are adjacent
iff they share at least one common output symbol. -/
def DMChannel.confusabilityGraph {X Y : Type*} [DecidableEq X] [Fintype Y]
    (ch : DMChannel X Y) : FinGraph X where
  adj x₁ x₂ := decide (x₁ ≠ x₂) && decide (∃ y : Y, ch.canEmit x₁ y = true ∧ ch.canEmit x₂ y = true)
  symm x₁ x₂ := by
    by_cases h : x₁ = x₂
    · subst h; simp
    · have h' : x₂ ≠ x₁ := Ne.symm h
      have heq : (∃ y : Y, ch.canEmit x₁ y = true ∧ ch.canEmit x₂ y = true) ↔
          (∃ y : Y, ch.canEmit x₂ y = true ∧ ch.canEmit x₁ y = true) :=
        ⟨fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩, fun ⟨y, h1, h2⟩ => ⟨y, h2, h1⟩⟩
      simp [h, h', heq]
  loopless x := by simp

/-- Adaptive `T`-round feedback strategy tree for a single message over channel `(X, Y)`:
at each round the transmitter sends an input symbol `send : X` and branches on the noiseless
feedback output `y : Y` to obtain the remaining `(t)`-round subtree. -/
inductive FeedbackTree (X Y : Type*) : ℕ → Type _ where
  -- Terminal `0`-round strategy.
  | leaf : FeedbackTree X Y 0
  -- Send `send : X`, observe feedback `y : Y`, and continue with `next y`.
  | node {t : ℕ} (send : X) (next : Y → FeedbackTree X Y t) : FeedbackTree X Y (t + 1)

/-- Non-adaptive (history-independent) feedback tree sending a fixed input word `w : Fin T → X`. -/
def FeedbackTree.ofWord {X Y : Type*} : {T : ℕ} → (Fin T → X) → FeedbackTree X Y T
  | 0, _ => FeedbackTree.leaf
  | _ + 1, w => FeedbackTree.node (w 0) (fun _ => FeedbackTree.ofWord (fun i => w i.succ))

/-- Decidable compatibility predicate: output transcript `y : Fin T → Y` can be generated by the
channel under adaptive strategy `tree : FeedbackTree X Y T`. -/
def FeedbackTree.compatible {X Y : Type*} (ch : DMChannel X Y) :
    {T : ℕ} → FeedbackTree X Y T → (Fin T → Y) → Bool
  | 0, FeedbackTree.leaf, _ => true
  | _ + 1, FeedbackTree.node x next, y =>
      ch.canEmit x (y 0) && FeedbackTree.compatible ch (next (y 0)) (fun i => y i.succ)

/-- Every adaptive feedback tree admits at least one channel-compatible output transcript. -/
theorem FeedbackTree.exists_compatible {X Y : Type*} (ch : DMChannel X Y) :
    ∀ {T : ℕ} (tree : FeedbackTree X Y T), ∃ y : Fin T → Y, tree.compatible ch y = true
  | 0, FeedbackTree.leaf => ⟨Fin.elim0, rfl⟩
  | _ + 1, FeedbackTree.node x next => by
      obtain ⟨y₀, hy₀⟩ := ch.total x
      obtain ⟨yTail, hyTail⟩ := FeedbackTree.exists_compatible ch (next y₀)
      refine ⟨Fin.cons y₀ yTail, ?_⟩
      simp only [FeedbackTree.compatible, Fin.cons_zero, Fin.cons_succ, hy₀, hyTail, Bool.and_self]

/-- Characterization of compatibility for a non-adaptive word tree `FeedbackTree.ofWord w`. -/
theorem FeedbackTree.compatible_ofWord_iff {X Y : Type*} (ch : DMChannel X Y) :
    ∀ {T : ℕ} (w : Fin T → X) (y : Fin T → Y),
      (FeedbackTree.ofWord w).compatible ch y = true ↔ ∀ i : Fin T, ch.canEmit (w i) (y i) = true
  | 0, _, _ => by simp [FeedbackTree.ofWord, FeedbackTree.compatible]
  | _ + 1, w, y => by
      simp only [FeedbackTree.ofWord, FeedbackTree.compatible, Bool.and_eq_true,
        FeedbackTree.compatible_ofWord_iff, Fin.forall_fin_succ]

/-- A `T`-round zero-error feedback protocol transmitting `M` messages over channel `ch`:
no output transcript `y : Fin T → Y` is simultaneously compatible with two distinct messages. -/
structure FeedbackProtocol {X Y : Type*} (ch : DMChannel X Y) (T M : ℕ) where
  -- Adaptive feedback strategy tree for each message `m : Fin M`.
  strat : Fin M → FeedbackTree X Y T
  -- Zero-error condition: compatible transcript sets for distinct messages are disjoint.
  zeroError : ∀ m₁ m₂ : Fin M, ∀ y : Fin T → Y,
    (strat m₁).compatible ch y = true → (strat m₂).compatible ch y = true → m₁ = m₂

/-- Every zero-error feedback protocol admits a deterministic decoder recovering every message from
every channel-compatible output transcript. -/
theorem FeedbackProtocol.exists_decoder {X Y : Type*} {ch : DMChannel X Y} {T M : ℕ}
    (P : FeedbackProtocol ch T M) :
    ∃ dec : (Fin T → Y) → Option (Fin M),
      ∀ m : Fin M, ∀ y : Fin T → Y, (P.strat m).compatible ch y = true → dec y = some m := by
  classical
  refine ⟨fun y => if h : ∃ m : Fin M, (P.strat m).compatible ch y = true
      then some (Classical.choose h) else none, ?_⟩
  intro m y hm
  have hex : ∃ m' : Fin M, (P.strat m').compatible ch y = true := ⟨m, hm⟩
  simp only [hex, ↓reduceDIte, Option.some.injEq]
  exact P.zeroError _ m y (Classical.choose_spec hex) hm

/-- Pigeonhole upper bound: any `T`-round zero-error feedback protocol over `ch` transmits at most
`|Y| ^ T` messages. -/
theorem FeedbackProtocol.msgs_le_card_pow {X Y : Type*} [Fintype Y] {ch : DMChannel X Y}
    {T M : ℕ} (P : FeedbackProtocol ch T M) : M ≤ (Fintype.card Y) ^ T := by
  classical
  choose witness hwit using fun m : Fin M => (P.strat m).exists_compatible ch
  have hinj : Function.Injective witness := fun m₁ m₂ heq =>
    P.zeroError m₁ m₂ (witness m₁) (hwit m₁) (heq ▸ hwit m₂)
  have hcard := Fintype.card_le_of_injective witness hinj
  simpa [Fintype.card_pi] using hcard

/-- Existence of a `T`-round zero-error feedback protocol for `M` messages. -/
def HasFeedbackProtocol {X Y : Type*} (ch : DMChannel X Y) (T M : ℕ) : Prop :=
  Nonempty (FeedbackProtocol ch T M)

/-- Trivial `1`-message protocol over any channel (send any fixed symbol if `X` is nonempty, or
empty protocol for `M = 0`). -/
theorem hasFeedbackProtocol_zero {X Y : Type*} (ch : DMChannel X Y) (T : ℕ) :
    HasFeedbackProtocol ch T 0 :=
  ⟨⟨fun m => Fin.elim0 m, fun m => Fin.elim0 m⟩⟩

/-- Every nonempty input alphabet admits a `1`-message `T`-round feedback protocol. -/
theorem hasFeedbackProtocol_one {X Y : Type*} [Nonempty X] (ch : DMChannel X Y) (T : ℕ) :
    HasFeedbackProtocol ch T 1 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  exact ⟨⟨fun _ => FeedbackTree.ofWord (fun _ => x₀), fun m₁ m₂ _ _ _ => Subsingleton.elim m₁ m₂⟩⟩

/-- Downward closure in message count: `M' ≤ M` preserves `HasFeedbackProtocol`. -/
theorem HasFeedbackProtocol.mono {X Y : Type*} {ch : DMChannel X Y} {T M M' : ℕ}
    (h : HasFeedbackProtocol ch T M) (hle : M' ≤ M) : HasFeedbackProtocol ch T M' := by
  rcases h with ⟨P⟩
  refine ⟨⟨fun m => P.strat (Fin.castLE hle m), fun m₁ m₂ y h1 h2 => ?_⟩⟩
  exact Fin.castLE_injective hle (P.zeroError _ _ y h1 h2)

/-- Maximum number of zero-error messages transmissible in `T` rounds with noiseless feedback over
channel `ch`. -/
noncomputable def feedbackMaxMsgs {X Y : Type*} [Fintype Y] (ch : DMChannel X Y) (T : ℕ) : ℕ := by
  classical
  exact ((Finset.range ((Fintype.card Y) ^ T + 1)).filter
    (fun M => HasFeedbackProtocol ch T M)).sup id

/-- Every valid `T`-round protocol for `M` messages certifies `M ≤ feedbackMaxMsgs ch T`. -/
theorem le_feedbackMaxMsgs {X Y : Type*} [Fintype Y] {ch : DMChannel X Y} {T M : ℕ}
    (h : HasFeedbackProtocol ch T M) : M ≤ feedbackMaxMsgs ch T := by
  classical
  rcases h with ⟨P⟩
  have hle : M < (Fintype.card Y) ^ T + 1 := Nat.lt_succ_of_le P.msgs_le_card_pow
  unfold feedbackMaxMsgs
  exact Finset.le_sup (f := id)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hle, (⟨P⟩ : HasFeedbackProtocol ch T M)⟩)

/-- There exists an optimal `T`-round protocol achieving exact size `feedbackMaxMsgs ch T`. -/
theorem hasFeedbackProtocol_feedbackMaxMsgs {X Y : Type*} [Fintype Y]
    (ch : DMChannel X Y) (T : ℕ) :
    HasFeedbackProtocol ch T (feedbackMaxMsgs ch T) := by
  classical
  unfold feedbackMaxMsgs
  let F := (Finset.range ((Fintype.card Y) ^ T + 1)).filter (fun M => HasFeedbackProtocol ch T M)
  have hne : F.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.succ_pos _), hasFeedbackProtocol_zero ch T⟩⟩
  obtain ⟨M, hMF, hmax⟩ := Finset.exists_mem_eq_sup F hne id
  have hEq : F.sup id = M := hmax
  change HasFeedbackProtocol ch T (F.sup id)
  rw [hEq]
  exact (Finset.mem_filter.mp hMF).2

/-- Upper bound `feedbackMaxMsgs ch T ≤ |Y| ^ T`. -/
theorem feedbackMaxMsgs_le_card_pow {X Y : Type*} [Fintype Y] (ch : DMChannel X Y) (T : ℕ) :
    feedbackMaxMsgs ch T ≤ (Fintype.card Y) ^ T := by
  rcases hasFeedbackProtocol_feedbackMaxMsgs ch T with ⟨P⟩
  exact P.msgs_le_card_pow

/-- **Shannon (1956) Zero-Error Feedback Capacity `Θ_FB(ch)`:**
`Θ_FB(ch) = sup_{T ≥ 1} M_FB(ch, T)^{1 / T}`. -/
noncomputable def feedbackCap {X Y : Type*} [Fintype Y] (ch : DMChannel X Y) : ℝ :=
  ⨆ T : ℕ, (feedbackMaxMsgs ch (T + 1) : ℝ) ^ (1 / ((T + 1 : ℕ) : ℝ))

/-- Upper boundedness of the feedback capacity root sequence by `|Y|`. -/
theorem feedbackCap_bddAbove {X Y : Type*} [Fintype Y] (ch : DMChannel X Y) :
    BddAbove (Set.range fun T : ℕ =>
      (feedbackMaxMsgs ch (T + 1) : ℝ) ^ (1 / ((T + 1 : ℕ) : ℝ))) := by
  refine ⟨(Fintype.card Y : ℝ), ?_⟩
  rintro _ ⟨T, rfl⟩
  have hT_pos : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hle : (feedbackMaxMsgs ch (T + 1) : ℝ) ≤ ((Fintype.card Y : ℝ)) ^ (T + 1) := by
    exact_mod_cast feedbackMaxMsgs_le_card_pow ch (T + 1)
  calc (feedbackMaxMsgs ch (T + 1) : ℝ) ^ (1 / ((T + 1 : ℕ) : ℝ))
      ≤ (((Fintype.card Y : ℝ)) ^ (T + 1)) ^ (1 / ((T + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
    _ = ((Fintype.card Y : ℝ)) ^ (((T + 1 : ℕ) : ℝ) * (1 / ((T + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    _ = (Fintype.card Y : ℝ) := by
        rw [mul_one_div_cancel hT_pos.ne', Real.rpow_one]

/-- Every `T`-round protocol (`T ≥ 1`) for `M` messages certifies `M^{1 / T} ≤ Θ_FB(ch)`. -/
theorem feedbackCap_ge_root {X Y : Type*} [Fintype Y] (ch : DMChannel X Y) {T : ℕ} (hT : 1 ≤ T) :
    (feedbackMaxMsgs ch T : ℝ) ^ (1 / (T : ℝ)) ≤ feedbackCap ch := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hT
  exact le_ciSup (feedbackCap_bddAbove ch) k

/-- Universal upper bound criterion for `Θ_FB(ch)`: if `M_FB(ch, T) ≤ C ^ T` for all `T ≥ 1`
(`0 ≤ C`), then `Θ_FB(ch) ≤ C`. -/
theorem feedbackCap_le_of_pow_bound {X Y : Type*} [Fintype Y] (ch : DMChannel X Y) {C : ℝ}
    (hC : 0 ≤ C) (hpow : ∀ T : ℕ, 1 ≤ T → (feedbackMaxMsgs ch T : ℝ) ≤ C ^ T) :
    feedbackCap ch ≤ C := by
  refine ciSup_le fun k => ?_
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hle := hpow (k + 1) (by omega)
  calc (feedbackMaxMsgs ch (k + 1) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))
      ≤ (C ^ (k + 1)) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
    _ = C ^ (((k + 1 : ℕ) : ℝ) * (1 / ((k + 1 : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hC]
    _ = C := by
        rw [mul_one_div_cancel hk_pos.ne', Real.rpow_one]

/-- Every independent set in `(ch.confusabilityGraph)^{⊠ T}` induces a non-adaptive zero-error
feedback protocol of the same cardinality. -/
theorem nonFeedback_to_feedbackProtocol {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (ch : DMChannel X Y) (T : ℕ) {S : Finset (Fin T → X)}
    (hS : (ch.confusabilityGraph.strongPow T).IsIndepSet S) :
    HasFeedbackProtocol ch T S.card := by
  classical
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
  refine ⟨⟨fun m => FeedbackTree.ofWord (e m).1, fun m₁ m₂ y h1 h2 => ?_⟩⟩
  by_contra hne
  have hne_w : (e m₁).1 ≠ (e m₂).1 := fun h => hne (e.injective (Subtype.ext h))
  obtain ⟨i, hnei, hadji⟩ :=
    (ch.confusabilityGraph.strongPow_adj_eq_false_iff T hne_w).mp
      (hS (e m₁).1 (e m₁).2 (e m₂).1 (e m₂).2)
  have hc1 := (FeedbackTree.compatible_ofWord_iff ch (e m₁).1 y).mp h1 i
  have hc2 := (FeedbackTree.compatible_ofWord_iff ch (e m₂).1 y).mp h2 i
  have htrue : ch.confusabilityGraph.adj ((e m₁).1 i) ((e m₂).1 i) = true := by
    simp only [DMChannel.confusabilityGraph, hnei, ne_eq, not_false_eq_true, decide_true,
      Bool.true_and, decide_eq_true_eq]
    exact ⟨y i, hc1, hc2⟩
  rw [htrue] at hadji
  cases hadji

/-- **Feedback Dominates Non-Feedback (`shannonCap_le_feedbackCap`):**
For every finite discrete memoryless channel `ch`, `Θ(G(ch)) ≤ Θ_FB(ch)`. -/
theorem shannonCap_le_feedbackCap {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    (ch : DMChannel X Y) :
    ch.confusabilityGraph.shannonCap ≤ feedbackCap ch := by
  refine ciSup_le fun k => ?_
  obtain ⟨S, hS, hcS⟩ := (ch.confusabilityGraph.strongPow (k + 1)).exists_indepSet_card_eq
  have hle : ((ch.confusabilityGraph.strongPow (k + 1)).indepNum : ℝ) ≤
      (feedbackMaxMsgs ch (k + 1) : ℝ) := by
    rw [← hcS]
    exact_mod_cast le_feedbackMaxMsgs (nonFeedback_to_feedbackProtocol ch (k + 1) hS)
  calc ((ch.confusabilityGraph.strongPow (k + 1)).indepNum : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ))
      ≤ (feedbackMaxMsgs ch (k + 1) : ℝ) ^ (1 / ((k + 1 : ℕ) : ℝ)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hle (by positivity)
    _ ≤ feedbackCap ch := feedbackCap_ge_root ch (by omega)

end ChannelsAndFeedbackProtocols

section ShannonTheorem7

/-! ## Section 2: Shannon (1956) Theorem 7 — Fractional Cover Converse & General Achievability -/

/-- A fractional output cover `μ : Y → ℝ` of channel `ch`: nonnegative output weights whose sum
over outputs reachable from every input `x : X` is at least `1`. -/
structure FractionalOutputCover {X Y : Type*} [Fintype Y] (ch : DMChannel X Y) where
  -- Output weight function `μ : Y → ℝ`.
  weight : Y → ℝ
  -- Nonnegativity of output weights.
  nonneg : ∀ y : Y, 0 ≤ weight y
  -- Every input symbol is fractionally covered with total weight `≥ 1`.
  covers : ∀ x : X, 1 ≤ ∑ y : Y, if ch.canEmit x y = true then weight y else 0

/-- Total weight `∑ y, μ(y)` of a fractional output cover. -/
def FractionalOutputCover.totalWeight {X Y : Type*} [Fintype Y] {ch : DMChannel X Y}
    (cov : FractionalOutputCover ch) : ℝ :=
  ∑ y : Y, cov.weight y

/-- Nonnegativity of total cover weight. -/
theorem FractionalOutputCover.totalWeight_nonneg {X Y : Type*} [Fintype Y] {ch : DMChannel X Y}
    (cov : FractionalOutputCover ch) : 0 ≤ cov.totalWeight :=
  Finset.sum_nonneg fun y _ => cov.nonneg y

/-- Inductive product-measure lower bound: for every adaptive `T`-round feedback tree `tree`, the
sum of `∏ t, μ(y_t)` over all transcripts `y` compatible with `tree` is at least `1`. -/
theorem feedbackTree_compatible_measure_ge_one {X Y : Type*} [Fintype Y] {ch : DMChannel X Y}
    (cov : FractionalOutputCover ch) :
    ∀ {T : ℕ} (tree : FeedbackTree X Y T),
      1 ≤ ∑ y : Fin T → Y,
        if tree.compatible ch y = true then (∏ t : Fin T, cov.weight (y t)) else 0
  | 0, FeedbackTree.leaf => by
      simp [FeedbackTree.compatible]
  | T + 1, FeedbackTree.node x next => by
      -- Split `y : Fin (T + 1) → Y` into `(y 0, fun i => y i.succ)` via `Fin.consEquiv`.
      let e : (Y × (Fin T → Y)) ≃ (Fin (T + 1) → Y) :=
        { toFun := fun p => Fin.cons p.1 p.2
          invFun := fun y => (y 0, fun i => y i.succ)
          left_inv := fun p => Prod.ext (by simp) (funext fun i => by simp)
          right_inv := fun y => by
            funext i
            refine Fin.cases ?_ ?_ i
            · simp
            · intro j; simp }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      have hsplit : ∀ y₀ : Y,
          (∑ yTail : Fin T → Y,
            if (FeedbackTree.node x next).compatible ch (e (y₀, yTail)) = true
            then ∏ t : Fin (T + 1), cov.weight (e (y₀, yTail) t) else 0) =
          (if ch.canEmit x y₀ = true then cov.weight y₀ else 0) *
          (∑ yTail : Fin T → Y,
            if (next y₀).compatible ch yTail = true then ∏ t : Fin T, cov.weight (yTail t) else 0) := by
        intro y₀
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun yTail _ => ?_
        dsimp only [e, Equiv.coe_fn_mk]
        simp only [FeedbackTree.compatible, Fin.cons_zero, Fin.cons_succ, Fin.prod_univ_succ]
        cases ch.canEmit x y₀ <;> cases (next y₀).compatible ch yTail <;> simp
      simp_rw [hsplit]
      have hge : ∑ y₀ : Y, (if ch.canEmit x y₀ = true then cov.weight y₀ else 0) *
          (∑ yTail : Fin T → Y,
            if (next y₀).compatible ch yTail = true then ∏ t : Fin T, cov.weight (yTail t) else 0) ≥
          ∑ y₀ : Y, (if ch.canEmit x y₀ = true then cov.weight y₀ else 0) * 1 := by
        refine Finset.sum_le_sum fun y₀ _ => ?_
        have hnn : 0 ≤ (if ch.canEmit x y₀ = true then cov.weight y₀ else 0) := by
          split_ifs
          · exact cov.nonneg y₀
          · exact le_refl 0
        exact mul_le_mul_of_nonneg_left (feedbackTree_compatible_measure_ge_one cov (next y₀)) hnn
      simp only [mul_one] at hge
      exact (cov.covers x).trans hge

/-- **Shannon (1956) Theorem 7 Converse (`shannon56_thm7_converse_upper_bound`):**
Every `T`-round zero-error feedback protocol has at most `(∑ y, μ y) ^ T` messages, and hence
`Θ_FB(ch) ≤ ∑ y, μ y` for every fractional output cover `μ`. -/
theorem shannon56_thm7_converse_upper_bound {X Y : Type*} [Fintype Y] {ch : DMChannel X Y}
    (cov : FractionalOutputCover ch) :
    (∀ T M : ℕ, HasFeedbackProtocol ch T M → (M : ℝ) ≤ cov.totalWeight ^ T) ∧
    feedbackCap ch ≤ cov.totalWeight := by
  have hpow : ∀ T M : ℕ, HasFeedbackProtocol ch T M → (M : ℝ) ≤ cov.totalWeight ^ T := by
    intro T M ⟨P⟩
    have hprod_sum : ∑ y : Fin T → Y, ∏ t : Fin T, cov.weight (y t) = cov.totalWeight ^ T := by
      have h := (Fintype.prod_sum (fun (_ : Fin T) (y : Y) => cov.weight y)).symm
      rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rfl
    have hdisj_sum : ∑ m : Fin M, ∑ y : Fin T → Y,
        (if (P.strat m).compatible ch y = true then ∏ t : Fin T, cov.weight (y t) else 0) ≤
        ∑ y : Fin T → Y, ∏ t : Fin T, cov.weight (y t) := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun y _ => ?_
      have hprod_nn : 0 ≤ ∏ t : Fin T, cov.weight (y t) :=
        Finset.prod_nonneg fun t _ => cov.nonneg (y t)
      by_cases hex : ∃ m : Fin M, (P.strat m).compatible ch y = true
      · obtain ⟨m₀, hm₀⟩ := hex
        rw [Finset.sum_eq_single m₀]
        · simp [hm₀]
        · intro m _ hne
          have hfalse : (P.strat m).compatible ch y = false := by
            cases hc : (P.strat m).compatible ch y with
            | false => rfl
            | true => exact False.elim (hne (P.zeroError m m₀ y hc hm₀))
          simp [hfalse]
        · intro hnm; exact False.elim (hnm (Finset.mem_univ m₀))
      · push Not at hex
        have hzero : ∑ m : Fin M,
            (if (P.strat m).compatible ch y = true then ∏ t : Fin T, cov.weight (y t) else 0) = 0 :=
          Finset.sum_eq_zero fun m _ => by simp [hex m]
        rw [hzero]
        exact hprod_nn
    have hlb : (M : ℝ) ≤ ∑ m : Fin M, ∑ y : Fin T → Y,
        (if (P.strat m).compatible ch y = true then ∏ t : Fin T, cov.weight (y t) else 0) := by
      calc (M : ℝ) = ∑ _m : Fin M, (1 : ℝ) := by simp
        _ ≤ ∑ m : Fin M, ∑ y : Fin T → Y,
              (if (P.strat m).compatible ch y = true then ∏ t : Fin T, cov.weight (y t) else 0) :=
            Finset.sum_le_sum fun m _ => feedbackTree_compatible_measure_ge_one cov (P.strat m)
    linarith [hlb, hdisj_sum, hprod_sum]
  refine ⟨hpow, feedbackCap_le_of_pow_bound ch cov.totalWeight_nonneg fun T _ => ?_⟩
  exact hpow T (feedbackMaxMsgs ch T) (hasFeedbackProtocol_feedbackMaxMsgs ch T)

/-- One-step bin-splitting recursion: given a `T`-round protocol for `K` messages and an assignment
of bin capacities `cap : X → ℕ` whose sum over inputs reachable from every output `y : Y` is at
most `K`, there is a `(T + 1)`-round zero-error feedback protocol for `∑ x, cap x` messages. -/
theorem feedbackProtocol_bin_split_step {X Y : Type*} [Fintype X] [DecidableEq X]
    {ch : DMChannel X Y} {T K : ℕ} (P : FeedbackProtocol ch T K)
    (cap : X → ℕ)
    (hload : ∀ y : Y, (∑ x : X, if ch.canEmit x y = true then cap x else 0) ≤ K) :
    HasFeedbackProtocol ch (T + 1) (∑ x : X, cap x) := by
  classical
  -- Order `X` via `Fin (Fintype.card X)` and index the disjoint union `Σ x : X, Fin (cap x)`.
  let MsgType := Σ x : X, Fin (cap x)
  have hcardMsg : Fintype.card MsgType = ∑ x : X, cap x := by
    simp [MsgType, Fintype.card_sigma, Fintype.card_fin]
  let eMsg : Fin (∑ x : X, cap x) ≃ MsgType := (Fintype.equivFinOfCardEq hcardMsg).symm
  -- For each output `y : Y`, embed the surviving pairs `(x, j)` with `canEmit x y = true` into `Fin K`.
  let Surv (y : Y) := Σ x : {x : X // ch.canEmit x y = true}, Fin (cap x.1)
  have hcardSurv : ∀ y : Y, Fintype.card (Surv y) ≤ K := by
    intro y
    have h1 : Fintype.card (Surv y) =
        ∑ x : {x : X // ch.canEmit x y = true}, cap x.1 := by
      simp [Surv, Fintype.card_sigma, Fintype.card_fin]
    have h2 : ∑ x : {x : X // ch.canEmit x y = true}, cap x.1 =
        ∑ x : X, if ch.canEmit x y = true then cap x else 0 := by
      rw [← Finset.sum_filter,
        ← Finset.sum_subtype (Finset.univ.filter (fun x => ch.canEmit x y = true))
          (fun _ => by simp) cap]
    rw [h1, h2]
    exact hload y
  let eSurv (y : Y) : Surv y ↪ Fin K :=
    (Fintype.equivFin (Surv y)).toEmbedding.trans (Fin.castLEEmb (hcardSurv y))
  -- Build the `(T + 1)`-round strategy for message `m`: send `(eMsg m).1`, then on feedback `y`
  -- re-index into `Fin K` via `eSurv y` when `canEmit x y = true` (or any dummy tree when false).
  let strat : Fin (∑ x : X, cap x) → FeedbackTree X Y (T + 1) := fun m =>
    let pair := eMsg m
    FeedbackTree.node pair.1 fun y =>
      if h : ch.canEmit pair.1 y = true then
        P.strat (eSurv y ⟨⟨pair.1, h⟩, pair.2⟩)
      else
        FeedbackTree.ofWord (fun _ => pair.1)
  refine ⟨⟨strat, ?_⟩⟩
  intro m₁ m₂ y h1 h2
  simp only [strat, FeedbackTree.compatible] at h1 h2
  rw [Bool.and_eq_true] at h1 h2
  rcases h1 with ⟨he1, ht1⟩
  rcases h2 with ⟨he2, ht2⟩
  simp only [he1, ↓reduceDIte] at ht1
  simp only [he2, ↓reduceDIte] at ht2
  have hsub := P.zeroError _ _ (fun i => y i.succ) ht1 ht2
  have hsurv := (eSurv (y 0)).injective hsub
  have hx : (eMsg m₁).1 = (eMsg m₂).1 := congrArg (fun s => s.1.1) hsurv
  have heqPair : eMsg m₁ = eMsg m₂ := Sigma.ext hx (Sigma.mk.inj_iff.mp hsurv).2
  exact eMsg.injective heqPair

/-- Two non-confusable input symbols `x₀, x₁` yield `2 ^ r ≤ feedbackMaxMsgs ch r` for all `r`. -/
theorem two_pow_le_feedbackMaxMsgs_of_nonconfusable {X Y : Type*} [Fintype Y]
    {ch : DMChannel X Y} {x₀ x₁ : X}
    (hsep : ∀ y : Y, ¬(ch.canEmit x₀ y = true ∧ ch.canEmit x₁ y = true)) (r : ℕ) :
    2 ^ r ≤ feedbackMaxMsgs ch r := by
  have hprot : HasFeedbackProtocol ch r (2 ^ r) := by
    let e : Fin (2 ^ r) ≃ (Fin r → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨⟨fun m => FeedbackTree.ofWord (fun i => if e m i then x₁ else x₀), ?_⟩⟩
    intro m₁ m₂ y h1 h2
    by_contra hne
    have hne_f : e m₁ ≠ e m₂ := fun h => hne (e.injective h)
    have hex : ∃ i : Fin r, e m₁ i ≠ e m₂ i := by
      by_contra hall; push Not at hall; exact hne_f (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hc1 := (FeedbackTree.compatible_ofWord_iff ch _ y).mp h1 i
    have hc2 := (FeedbackTree.compatible_ofWord_iff ch _ y).mp h2 i
    cases hb1 : e m₁ i <;> cases hb2 : e m₂ i <;> simp [hb1, hb2] at hi hc1 hc2
    · exact hsep (y i) ⟨hc1, hc2⟩
    · exact hsep (y i) ⟨hc2, hc1⟩
  exact le_feedbackMaxMsgs hprot

/-- **Shannon (1956) Theorem 7 General Constructive Achievability
(`shannon56_thm7_general_achievability`):**
For any channel `ch` admitting two non-confusable inputs (`α(G) ≥ 2`) and any nonnegative integer
input weighting `q : X → ℕ` with total `D = ∑ x, q x` and maximum output load
`B = max_y ∑_{x : canEmit x y} q x` satisfying `1 ≤ B < D`, the constructive bin-splitting
protocol achieves `(D : ℝ) / (B : ℝ) ≤ Θ_FB(ch)`. -/
theorem shannon56_thm7_general_achievability {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y]
    {ch : DMChannel X Y} {x₀ x₁ : X}
    (hsep : ∀ y : Y, ¬(ch.canEmit x₀ y = true ∧ ch.canEmit x₁ y = true))
    (q : X → ℕ) (B : ℕ)
    (hB1 : 1 ≤ B) (hBD : B < ∑ x : X, q x)
    (hload : ∀ y : Y, (∑ x : X, if ch.canEmit x y = true then q x else 0) ≤ B) :
    ((∑ x : X, q x : ℕ) : ℝ) / (B : ℝ) ≤ feedbackCap ch := by
  set D : ℕ := ∑ x : X, q x
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by omega : 0 < B) hBD.le)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast hB1
  -- Recursive step: `D * (M_FB(t) / B) ≤ M_FB(t + 1)`.
  have hstep : ∀ t : ℕ, D * (feedbackMaxMsgs ch t / B) ≤ feedbackMaxMsgs ch (t + 1) := by
    intro t
    rcases hasFeedbackProtocol_feedbackMaxMsgs ch t with ⟨P⟩
    let m : ℕ := feedbackMaxMsgs ch t / B
    have hprot := feedbackProtocol_bin_split_step P (fun x => q x * m) fun y => by
      have h1 : (∑ x : X, if ch.canEmit x y = true then q x * m else 0) =
          (∑ x : X, if ch.canEmit x y = true then q x else 0) * m := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [h1]
      exact (Nat.mul_le_mul_right m (hload y)).trans (Nat.mul_div_le (feedbackMaxMsgs ch t) B)
    have hsum : ∑ x : X, q x * m = D * m := by rw [← Finset.sum_mul]
    rw [hsum] at hprot
    exact le_feedbackMaxMsgs hprot
  -- Linear shift constant `c = D * B / (D - B)` so `M_FB(r + t) - c ≥ (D / B)^t`.
  have hDB_pos : (0 : ℝ) < (D : ℝ) - (B : ℝ) := by
    have : (B : ℝ) < (D : ℝ) := by exact_mod_cast hBD
    linarith
  set c : ℝ := (D : ℝ) * (B : ℝ) / ((D : ℝ) - (B : ℝ))
  have hc_pos : 0 < c := by positivity
  -- Choose `r ≥ 1` with `c + 1 ≤ 2 ^ r`.
  obtain ⟨r0, hr0⟩ := FinGraph.exists_pow_gt_real (r := (2 : ℝ)) (c + 1) (by norm_num)
  let r := r0 + 1
  have hr_ge : c + 1 ≤ (feedbackMaxMsgs ch r : ℝ) := by
    have h2r : c + 1 ≤ (2 : ℝ) ^ r := by
      have hmono : (2 : ℝ) ^ r0 ≤ (2 : ℝ) ^ (r0 + 1) := by
        rw [pow_succ]
        have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ r0 := by positivity
        linarith
      linarith
    have hfb : (2 : ℝ) ^ r ≤ (feedbackMaxMsgs ch r : ℝ) := by
      exact_mod_cast two_pow_le_feedbackMaxMsgs_of_nonconfusable hsep r
    linarith
  -- Induction on `t`: `((D : ℝ) / (B : ℝ)) ^ t ≤ (feedbackMaxMsgs ch (r + t) : ℝ) - c`.
  have hind : ∀ t : ℕ, ((D : ℝ) / (B : ℝ)) ^ t ≤ (feedbackMaxMsgs ch (r + t) : ℝ) - c := by
    intro t
    induction t with
    | zero => simpa using (by linarith : (1 : ℝ) ≤ (feedbackMaxMsgs ch r : ℝ) - c)
    | succ t ih =>
        have hst : (D : ℝ) * ((feedbackMaxMsgs ch (r + t) / B : ℕ) : ℝ) ≤
            (feedbackMaxMsgs ch (r + t + 1) : ℝ) := by
          exact_mod_cast hstep (r + t)
        have hdiv_nat : (feedbackMaxMsgs ch (r + t) : ℝ) - (B : ℝ) ≤
            (B : ℝ) * ((feedbackMaxMsgs ch (r + t) / B : ℕ) : ℝ) := by
          have hdm := Nat.div_add_mod (feedbackMaxMsgs ch (r + t)) B
          have hmod := Nat.mod_lt (feedbackMaxMsgs ch (r + t)) (by omega : 0 < B)
          have h1 : feedbackMaxMsgs ch (r + t) ≤ B * (feedbackMaxMsgs ch (r + t) / B) + B := by
            omega
          have h1R : (feedbackMaxMsgs ch (r + t) : ℝ) ≤
              (B : ℝ) * ((feedbackMaxMsgs ch (r + t) / B : ℕ) : ℝ) + (B : ℝ) := by
            exact_mod_cast h1
          linarith
        have hfloor : ((D : ℝ) / (B : ℝ)) * (feedbackMaxMsgs ch (r + t) : ℝ) - (D : ℝ) ≤
            (feedbackMaxMsgs ch (r + t + 1) : ℝ) := by
          have hmul : ((D : ℝ) / (B : ℝ)) * ((feedbackMaxMsgs ch (r + t) : ℝ) - (B : ℝ)) ≤
              ((D : ℝ) / (B : ℝ)) * ((B : ℝ) * ((feedbackMaxMsgs ch (r + t) / B : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv_nat (by positivity)
          have hleft : ((D : ℝ) / (B : ℝ)) * ((feedbackMaxMsgs ch (r + t) : ℝ) - (B : ℝ)) =
              ((D : ℝ) / (B : ℝ)) * (feedbackMaxMsgs ch (r + t) : ℝ) - (D : ℝ) := by
            field_simp [hB_pos.ne']
          have hright : ((D : ℝ) / (B : ℝ)) *
              ((B : ℝ) * ((feedbackMaxMsgs ch (r + t) / B : ℕ) : ℝ)) =
              (D : ℝ) * ((feedbackMaxMsgs ch (r + t) / B : ℕ) : ℝ) := by
            field_simp [hB_pos.ne']
          linarith
        have hshift : ((D : ℝ) / (B : ℝ)) * ((feedbackMaxMsgs ch (r + t) : ℝ) - c) =
            ((D : ℝ) / (B : ℝ)) * (feedbackMaxMsgs ch (r + t) : ℝ) - (D : ℝ) - c := by
          dsimp only [c]
          field_simp [hB_pos.ne', hDB_pos.ne']
          ring
        have hstep_ih : ((D : ℝ) / (B : ℝ)) ^ (t + 1) ≤
            ((D : ℝ) / (B : ℝ)) * ((feedbackMaxMsgs ch (r + t) : ℝ) - c) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left ih (by positivity)
        have hadd : r + (t + 1) = r + t + 1 := by omega
        rw [hadd]
        linarith
  -- Pass to the limit `t → ∞`: `((D/B)^t)^{1/(r+t)} → D/B`.
  by_contra hlt
  push Not at hlt
  set ρ : ℝ := (D : ℝ) / (B : ℝ)
  have hρ_gt1 : 1 < ρ := (one_lt_div hB_pos).mpr (by exact_mod_cast hBD)
  have hθ_pos : 0 < feedbackCap ch := by
    have h1 : (2 : ℝ) ≤ (feedbackMaxMsgs ch 1 : ℝ) := by
      exact_mod_cast two_pow_le_feedbackMaxMsgs_of_nonconfusable hsep 1
    have hge := feedbackCap_ge_root ch (T := 1) (by decide)
    simp only [Nat.cast_one, div_one, Real.rpow_one] at hge
    linarith
  set ratio : ℝ := ρ / feedbackCap ch
  have hratio_gt1 : 1 < ratio := (one_lt_div hθ_pos).mpr hlt
  obtain ⟨t, ht⟩ := FinGraph.exists_pow_gt_real ((feedbackCap ch) ^ r) hratio_gt1
  have hpow_gt : (feedbackCap ch) ^ (r + t) < ρ ^ t := by
    rw [div_pow, lt_div_iff₀ (pow_pos hθ_pos t)] at ht
    rw [pow_add]
    linarith
  have hfb_ge : ρ ^ t ≤ (feedbackMaxMsgs ch (r + t) : ℝ) := by
    have := hind t
    linarith
  have hN1 : 1 ≤ r + t := by dsimp only [r]; omega
  have hNpos : (0 : ℝ) < ((r + t : ℕ) : ℝ) := by exact_mod_cast hN1
  have hroot := feedbackCap_ge_root ch hN1
  have hθ_lt : feedbackCap ch < (feedbackMaxMsgs ch (r + t) : ℝ) ^ (1 / ((r + t : ℕ) : ℝ)) := by
    calc feedbackCap ch = ((feedbackCap ch) ^ (r + t)) ^ (1 / ((r + t : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hθ_pos.le,
            mul_one_div_cancel hNpos.ne', Real.rpow_one]
      _ < (feedbackMaxMsgs ch (r + t) : ℝ) ^ (1 / ((r + t : ℕ) : ℝ)) :=
          Real.rpow_lt_rpow (pow_nonneg hθ_pos.le _) (lt_of_lt_of_le hpow_gt hfb_ge) (by positivity)
  linarith

end ShannonTheorem7

section PentagonFeedbackWitness

/-! ## Section 3: Pentagon Channel `C_5`, `Θ(C_5) = √5`, Explicit `M = 26` (`416` Transcripts) Protocol -/

/-- The canonical Shannon (1956) pentagon channel on `X = Y = Fin 5`:
input `x` emits either `x` or `x + 1 (mod 5)`. -/
def pentagonChannel : DMChannel (Fin 5) (Fin 5) where
  canEmit x y := decide (y = x ∨ y = x + 1)
  total x := ⟨x, by simp⟩

/-- The `5`-cycle confusability graph `C_5 = pentagonChannel.confusabilityGraph`. -/
def pentagonGraph : FinGraph (Fin 5) :=
  pentagonChannel.confusabilityGraph

/-- Kernel-checked verification that `pentagonGraph` is the cycle graph `C_5`:
`u ~ v ↔ v = u + 1 ∨ u = v + 1` in `Fin 5`. -/
theorem pentagonGraph_eq_c5 :
    ∀ u v : Fin 5, pentagonGraph.adj u v = decide (v = u + 1 ∨ u = v + 1) := by
  decide

/-- Explicit `5`-element independent set `{(0,0), (1,2), (2,4), (3,1), (4,3)}` in `C_5^{⊠ 2}`. -/
def pentagonSqIndep5 : Finset (Fin 2 → Fin 5) :=
  {![0, 0], ![1, 2], ![2, 4], ![3, 1], ![4, 3]}

/-- Verification that `pentagonSqIndep5` is an independent set of cardinality `5` in `C_5^{⊠ 2}`. -/
theorem pentagonSqIndep5_spec :
    (pentagonGraph.strongPow 2).IsIndepSet pentagonSqIndep5 ∧ pentagonSqIndep5.card = 5 := by
  decide

/-- Explicit `3`-dimensional Lovász umbrella orthonormal representation of `C_5` with exact value
`√5` (pure algebraic radicals, zero trigonometry). -/
noncomputable def pentagonOrthoRep : OrthoRep pentagonGraph 3 := by
  set s5 : ℝ := Real.sqrt 5
  have hs5_pos : 0 < s5 := Real.sqrt_pos.mpr (by norm_num)
  have hs5_sq : s5 * s5 = 5 := Real.mul_self_sqrt (by norm_num)
  have hs5_gt2 : 2 < s5 := by
    have : (2 : ℝ) = Real.sqrt 4 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set a : ℝ := 1 / Real.sqrt s5
  have ha_sq : a * a = 1 / s5 := by
    dsimp only [a]; rw [one_div_mul_one_div, Real.mul_self_sqrt hs5_pos.le]
  set b : ℝ := Real.sqrt (1 - 1 / s5)
  have hb_arg : 0 ≤ 1 - 1 / s5 := by
    have : 1 / s5 ≤ 1 := div_le_one_of_le₀ (by linarith) hs5_pos.le
    linarith
  have hb_sq : b * b = 1 - 1 / s5 := Real.mul_self_sqrt hb_arg
  set c1 : ℝ := (s5 - 1) / 4
  set c2 : ℝ := -(s5 + 1) / 4
  set u1 : ℝ := Real.sqrt (10 + 2 * s5) / 4
  set u2 : ℝ := Real.sqrt (10 - 2 * s5) / 4
  have h10p : 0 ≤ 10 + 2 * s5 := by linarith
  have h10m : 0 ≤ 10 - 2 * s5 := by
    have hlt3 : s5 < 3 := by
      have : (3 : ℝ) = Real.sqrt 9 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [this]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hu1_sq : u1 * u1 = (10 + 2 * s5) / 16 := by
    dsimp only [u1]
    rw [div_mul_div_comm, Real.mul_self_sqrt h10p]; norm_num
  have hu2_sq : u2 * u2 = (10 - 2 * s5) / 16 := by
    dsimp only [u2]
    rw [div_mul_div_comm, Real.mul_self_sqrt h10m]; norm_num
  have hu1u2 : u1 * u2 = s5 / 4 := by
    dsimp only [u1, u2]
    rw [div_mul_div_comm, ← Real.sqrt_mul h10p]
    have hprod : (10 + 2 * s5) * (10 - 2 * s5) = (4 * s5) ^ 2 := by
      have : (4 * s5) ^ 2 = 16 * (s5 * s5) := by ring
      nlinarith [hs5_sq]
    rw [hprod, Real.sqrt_sq (by linarith)]
    ring
  have hc1u1 : c1 * c1 + u1 * u1 = 1 := by
    rw [hu1_sq]; dsimp only [c1]; nlinarith [hs5_sq]
  have hc2u2 : c2 * c2 + u2 * u2 = 1 := by
    rw [hu2_sq]; dsimp only [c2]; nlinarith [hs5_sq]
  have hortho_base : a * a + b * b * c2 = 0 := by
    rw [ha_sq, hb_sq]; dsimp only [c2]
    field_simp [hs5_pos.ne']
    nlinarith [hs5_sq]
  have hdot_13 : c1 * c2 - u1 * u2 = c2 := by
    rw [hu1u2]; dsimp only [c1, c2]; nlinarith [hs5_sq]
  have hdot_14 : c1 * c1 - u1 * u1 = c2 := by
    rw [hu1_sq]; dsimp only [c1, c2]; nlinarith [hs5_sq]
  let vx : Fin 5 → ℝ := fun i =>
    match i with | ⟨0, _⟩ => 1 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c2 | ⟨4, _⟩ => c1
  let vy : Fin 5 → ℝ := fun i =>
    match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => u1 | ⟨2, _⟩ => u2 | ⟨3, _⟩ => -u2 | ⟨4, _⟩ => -u1
  have hvec_norm : ∀ i : Fin 5,
      realDot ![a, b * vx i, b * vy i] ![a, b * vx i, b * vy i] = 1 := by
    intro i
    simp only [realDot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    have hxy : vx i * vx i + vy i * vy i = 1 := by
      fin_cases i
      · change 1 * 1 + 0 * 0 = 1; ring
      · change c1 * c1 + u1 * u1 = 1; exact hc1u1
      · change c2 * c2 + u2 * u2 = 1; exact hc2u2
      · change c2 * c2 + (-u2) * (-u2) = 1; linarith [hc2u2]
      · change c1 * c1 + (-u1) * (-u1) = 1; linarith [hc1u1]
    have hfact : a * a + b * vx i * (b * vx i) + b * vy i * (b * vy i) =
        a * a + (b * b) * (vx i * vx i + vy i * vy i) := by ring
    rw [hfact, hxy, ha_sq, hb_sq]
    ring
  have hortho_xy : ∀ i j : Fin 5, i ≠ j → ¬ (decide (j = i + 1 ∨ i = j + 1) = true) →
      vx i * vx j + vy i * vy j = c2 := by
    intro i j hij hadj
    fin_cases i <;> fin_cases j <;> dsimp only [vx, vy] <;>
      first
      | exact absurd rfl hij
      | (exfalso; exact hadj (by decide))
      | linarith [hdot_13, hdot_14]
  refine
    { handle := ![1, 0, 0]
      vec := fun i => ![a, b * vx i, b * vy i]
      val := s5
      val_pos := hs5_pos
      handle_norm := by simp [realDot, Fin.sum_univ_three]
      vec_norm := hvec_norm
      ortho := fun i j hij hadj => by
        rw [pentagonGraph_eq_c5] at hadj
        simp only [realDot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val]
        have hfact : a * a + b * vx i * (b * vx j) + b * vy i * (b * vy j) =
            a * a + (b * b) * (vx i * vx j + vy i * vy j) := by ring
        rw [hfact, hortho_xy i j hij (by rw [hadj]; decide)]
        exact hortho_base
      val_bound := fun i => by
        simp only [realDot, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val, one_mul, zero_mul, add_zero]
        rw [sq, ha_sq, mul_one_div_cancel hs5_pos.ne'] }

/-- Exact Shannon capacity and Lovász theta of the pentagon:
`Θ(C_5) = ϑ(C_5) = √5`. -/
theorem pentagon_shannonCap_eq_sqrt5 :
    pentagonGraph.shannonCap = Real.sqrt 5 ∧ lovaszThetaSDP pentagonGraph ≤ Real.sqrt 5 := by
  have hub : pentagonGraph.shannonCap ≤ Real.sqrt 5 := by
    have h := OrthoRep.shannonCap_le pentagonOrthoRep
    simpa [pentagonOrthoRep] using h
  have hlb : Real.sqrt 5 ≤ pentagonGraph.shannonCap := by
    have h5 : 5 ≤ (pentagonGraph.strongPow 2).indepNum :=
      calc
        5 = pentagonSqIndep5.card := pentagonSqIndep5_spec.2.symm
        _ ≤ (pentagonGraph.strongPow 2).indepNum := FinGraph.card_le_indepNum pentagonSqIndep5_spec.1
    have hsq : Real.sqrt (5 : ℝ) ≤ Real.sqrt ((pentagonGraph.strongPow 2).indepNum : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast h5)
    exact hsq.trans pentagonGraph.sqrt_indepNum_strongPow_two_le_shannonCap
  have hθ : lovaszThetaSDP pentagonGraph ≤ Real.sqrt 5 := by
    have h := OrthoRep.lovaszThetaSDP_le pentagonOrthoRep
    simpa [pentagonOrthoRep] using h
  exact ⟨le_antisymm hub hlb, hθ⟩

/-- Optimal bin sizes for the `4`-round feedback protocol on `C_5`:
- `4` rounds remaining (`M ≤ 30`, used for `M = 26`): `[6, 6, 6, 6, 6]`
- `3` rounds remaining (`M ≤ 12`): `[3, 2, 3, 2, 2]` (every adjacent cyclic sum `≤ 5`)
- `2` rounds remaining (`M ≤ 5`): `[1, 1, 1, 1, 1]` (every adjacent cyclic sum `≤ 2`)
- `1` round remaining (`M ≤ 2`): `[1, 0, 1, 0, 0]` (non-adjacent symbols `0` and `2`). -/
def c5BinSizes : Nat → Fin 5 → Nat
  | 1 => ![1, 0, 1, 0, 0]
  | 2 => ![1, 1, 1, 1, 1]
  | 3 => ![3, 2, 3, 2, 2]
  | _ => ![6, 6, 6, 6, 6]

/-- Locate `(symbol, localOffset)` for active message index `idx` under `c5BinSizes rem`. -/
def c5Locate (rem idx : Nat) : Fin 5 × Nat :=
  let s := c5BinSizes rem
  if idx < s 0 then (0, idx)
  else if idx < s 0 + s 1 then (1, idx - s 0)
  else if idx < s 0 + s 1 + s 2 then (2, idx - (s 0 + s 1))
  else if idx < s 0 + s 1 + s 2 + s 3 then (3, idx - (s 0 + s 1 + s 2))
  else (4, idx - (s 0 + s 1 + s 2 + s 3))

/-- Re-index a surviving active message after transmitting `x` and receiving feedback `y` in `C_5`:
messages from `y - 1` occupy `[0, s(y-1))` and messages from `y` occupy `[s(y-1), s(y-1) + s(y))`. -/
def c5NextIdx (rem : Nat) (x y : Fin 5) (loc : Nat) : Nat :=
  let xPrev : Fin 5 := y - 1
  if x = xPrev then loc else c5BinSizes rem xPrev + loc

/-- Recursive `rem`-round adaptive feedback tree for active index `idx` on `C_5`. -/
def c5FeedbackTree : (rem : Nat) → Nat → FeedbackTree (Fin 5) (Fin 5) rem
  | 0, _ => FeedbackTree.leaf
  | rem + 1, idx =>
      let loc := c5Locate (rem + 1) idx
      FeedbackTree.node loc.1 fun y =>
        c5FeedbackTree rem (c5NextIdx (rem + 1) loc.1 y loc.2)

/-- Deterministic transcript produced on `C_5` by message `m : Fin 26` and `4` binary channel
noise choices `noise : Fin 4 → Bool` (`false` = `y = x`, `true` = `y = x + 1`). -/
def c5Feedback26Transcript (m : Fin 26) (noise : Fin 4 → Bool) : Fin 4 → Fin 5 :=
  let (x0, l0) := c5Locate 4 m.val
  let y0 : Fin 5 := if noise 0 then x0 + 1 else x0
  let i1 := c5NextIdx 4 x0 y0 l0
  let (x1, l1) := c5Locate 3 i1
  let y1 : Fin 5 := if noise 1 then x1 + 1 else x1
  let i2 := c5NextIdx 3 x1 y1 l1
  let (x2, l2) := c5Locate 2 i2
  let y2 : Fin 5 := if noise 2 then x2 + 1 else x2
  let i3 := c5NextIdx 2 x2 y2 l2
  let (x3, _) := c5Locate 1 i3
  let y3 : Fin 5 := if noise 3 then x3 + 1 else x3
  ![y0, y1, y2, y3]

/-- Prefix sum of bin sizes strictly before symbol `x : Fin 5` at remaining round `rem`. -/
def c5BinPrefix (rem : Nat) (x : Fin 5) : Nat :=
  let s := c5BinSizes rem
  match x.val with
  | 0 => 0
  | 1 => s 0
  | 2 => s 0 + s 1
  | 3 => s 0 + s 1 + s 2
  | _ => s 0 + s 1 + s 2 + s 3

/-- Invert one round of `c5NextIdx` + `c5Locate`: given remaining round `rem`, observed output `y`,
and next-round active index `nextIdx`, recover `(prevIdx, noiseBit)`. -/
def c5PrevStep (rem : Nat) (y : Fin 5) (nextIdx : Nat) : Nat × Bool :=
  let xPrev : Fin 5 := y - 1
  let sPrev := c5BinSizes rem xPrev
  if nextIdx < sPrev then
    (c5BinPrefix rem xPrev + nextIdx, true)
  else
    (c5BinPrefix rem y + (nextIdx - sPrev), false)

/-- Explicit backward zero-error decoder for the `4`-round `M = 26` pentagon feedback protocol,
recovering `(m.val, noise 0, noise 1, noise 2, noise 3)` from any valid output transcript `y`. -/
def c5Feedback26Decode (y : Fin 4 → Fin 5) : Nat × Bool × Bool × Bool × Bool :=
  let (i3, b3) :=
    if y 3 = 0 then (0, false)
    else if y 3 = 1 then (0, true)
    else if y 3 = 2 then (1, false)
    else (1, true)
  let (i2, b2) := c5PrevStep 2 (y 2) i3
  let (i1, b1) := c5PrevStep 3 (y 1) i2
  let (i0, b0) := c5PrevStep 4 (y 0) i1
  (i0, b0, b1, b2, b3)

/-- Fast `416`-case `decide` verification that `c5Feedback26Decode` is an exact left inverse of
`c5Feedback26Transcript` on all `26 × 16 = 416` input-noise pairs. -/
theorem c5Feedback26Decode_leftInverse :
    ∀ (m : Fin 26) (b0 b1 b2 b3 : Bool),
      c5Feedback26Decode (c5Feedback26Transcript m ![b0, b1, b2, b3]) =
        (m.val, b0, b1, b2, b3) := by
  decide

/-- Explicit decidable `416`-transcript collision-freedom check:
all `26 × 16 = 416` pairs `(m, noise) : Fin 26 × (Fin 4 → Bool)` produce pairwise distinct output
transcripts in `Fin 4 → Fin 5`. -/
theorem c5Feedback26_416_transcripts_injective :
    Fintype.card (Fin 26 × (Fin 4 → Bool)) = 416 ∧
    Function.Injective (fun p : Fin 26 × (Fin 4 → Bool) => c5Feedback26Transcript p.1 p.2) := by
  constructor
  · simp [Fintype.card_prod]
  · intro ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ heq
    have hvec : ∀ n : Fin 4 → Bool, ![n 0, n 1, n 2, n 3] = n := by
      intro n; funext t; fin_cases t <;> rfl
    have h1 := c5Feedback26Decode_leftInverse m₁ (n₁ 0) (n₁ 1) (n₁ 2) (n₁ 3)
    have h2 := c5Feedback26Decode_leftInverse m₂ (n₂ 0) (n₂ 1) (n₂ 2) (n₂ 3)
    rw [hvec n₁] at h1
    rw [hvec n₂] at h2
    have hdec : (m₁.val, n₁ 0, n₁ 1, n₁ 2, n₁ 3) = (m₂.val, n₂ 0, n₂ 1, n₂ 2, n₂ 3) := by
      rw [← h1, ← h2]; exact congrArg c5Feedback26Decode heq
    have hm : m₁ = m₂ := Fin.ext (congrArg Prod.fst hdec)
    have hn : n₁ = n₂ := by
      funext t
      have htail := congrArg Prod.snd hdec
      fin_cases t
      · exact congrArg Prod.fst htail
      · exact congrArg (fun p => p.2.1) htail
      · exact congrArg (fun p => p.2.2.1) htail
      · exact congrArg (fun p => p.2.2.2) htail
    exact Prod.ext hm hn

/-- Exact compatibility equivalence between `c5FeedbackTree 4 m.val` and `c5Feedback26Transcript`:
every compatible `4`-round output transcript `y` for message `m` equals
`c5Feedback26Transcript m noise` for the unique noise vector `noise t = decide (y t ≠ x_t)`. -/
theorem c5Feedback26_compatible_iff (m : Fin 26) (y : Fin 4 → Fin 5) :
    (c5FeedbackTree 4 m.val).compatible pentagonChannel y = true ↔
    ∃ noise : Fin 4 → Bool, c5Feedback26Transcript m noise = y := by
  have hstep : ∀ (x yv : Fin 5), pentagonChannel.canEmit x yv = true ↔
      ∃ b : Bool, (if b then x + 1 else x) = yv := by
    intro x yv
    simp only [pentagonChannel, decide_eq_true_eq]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨false, rfl⟩
      · exact ⟨true, rfl⟩
    · rintro ⟨b, rfl⟩
      cases b <;> simp
  constructor
  · set loc0 := c5Locate 4 m.val
    set i1 := c5NextIdx 4 loc0.1 (y 0) loc0.2
    set loc1 := c5Locate 3 i1
    set i2 := c5NextIdx 3 loc1.1 (y 1) loc1.2
    set loc2 := c5Locate 2 i2
    set i3 := c5NextIdx 2 loc2.1 (y 2) loc2.2
    set loc3 := c5Locate 1 i3
    have hcompat : (c5FeedbackTree 4 m.val).compatible pentagonChannel y = true ↔
        pentagonChannel.canEmit loc0.1 (y 0) = true ∧
        pentagonChannel.canEmit loc1.1 (y 1) = true ∧
        pentagonChannel.canEmit loc2.1 (y 2) = true ∧
        pentagonChannel.canEmit loc3.1 (y 3) = true := by
      change (pentagonChannel.canEmit loc0.1 (y 0) &&
        (pentagonChannel.canEmit loc1.1 (y 1) &&
          (pentagonChannel.canEmit loc2.1 (y 2) &&
            (pentagonChannel.canEmit loc3.1 (y 3) && true)))) = true ↔ _
      simp only [Bool.and_true, Bool.and_eq_true]
    rw [hcompat]
    rintro ⟨h0, h1, h2, h3⟩
    obtain ⟨b0, hb0⟩ := (hstep _ _).mp h0
    obtain ⟨b1, hb1⟩ := (hstep _ _).mp h1
    obtain ⟨b2, hb2⟩ := (hstep _ _).mp h2
    obtain ⟨b3, hb3⟩ := (hstep _ _).mp h3
    refine ⟨![b0, b1, b2, b3], ?_⟩
    have htr : c5Feedback26Transcript m ![b0, b1, b2, b3] = ![y 0, y 1, y 2, y 3] := by
      unfold c5Feedback26Transcript
      change ![if b0 then loc0.1 + 1 else loc0.1,
        (let y0' := if b0 then loc0.1 + 1 else loc0.1
         let i1' := c5NextIdx 4 loc0.1 y0' loc0.2
         let loc1' := c5Locate 3 i1'
         if b1 then loc1'.1 + 1 else loc1'.1),
        (let y0' := if b0 then loc0.1 + 1 else loc0.1
         let i1' := c5NextIdx 4 loc0.1 y0' loc0.2
         let loc1' := c5Locate 3 i1'
         let y1' := if b1 then loc1'.1 + 1 else loc1'.1
         let i2' := c5NextIdx 3 loc1'.1 y1' loc1'.2
         let loc2' := c5Locate 2 i2'
         if b2 then loc2'.1 + 1 else loc2'.1),
        (let y0' := if b0 then loc0.1 + 1 else loc0.1
         let i1' := c5NextIdx 4 loc0.1 y0' loc0.2
         let loc1' := c5Locate 3 i1'
         let y1' := if b1 then loc1'.1 + 1 else loc1'.1
         let i2' := c5NextIdx 3 loc1'.1 y1' loc1'.2
         let loc2' := c5Locate 2 i2'
         let y2' := if b2 then loc2'.1 + 1 else loc2'.1
         let i3' := c5NextIdx 2 loc2'.1 y2' loc2'.2
         let loc3' := c5Locate 1 i3'
         if b3 then loc3'.1 + 1 else loc3'.1)] = ![y 0, y 1, y 2, y 3]
      dsimp only
      rw [hb0]
      change ![y 0, if b1 then loc1.1 + 1 else loc1.1,
        (let y1' := if b1 then loc1.1 + 1 else loc1.1
         let i2' := c5NextIdx 3 loc1.1 y1' loc1.2
         let loc2' := c5Locate 2 i2'
         if b2 then loc2'.1 + 1 else loc2'.1),
        (let y1' := if b1 then loc1.1 + 1 else loc1.1
         let i2' := c5NextIdx 3 loc1.1 y1' loc1.2
         let loc2' := c5Locate 2 i2'
         let y2' := if b2 then loc2'.1 + 1 else loc2'.1
         let i3' := c5NextIdx 2 loc2'.1 y2' loc2'.2
         let loc3' := c5Locate 1 i3'
         if b3 then loc3'.1 + 1 else loc3'.1)] = ![y 0, y 1, y 2, y 3]
      dsimp only
      rw [hb1]
      change ![y 0, y 1, if b2 then loc2.1 + 1 else loc2.1,
        (let y2' := if b2 then loc2.1 + 1 else loc2.1
         let i3' := c5NextIdx 2 loc2.1 y2' loc2.2
         let loc3' := c5Locate 1 i3'
         if b3 then loc3'.1 + 1 else loc3'.1)] = ![y 0, y 1, y 2, y 3]
      dsimp only
      rw [hb2]
      change ![y 0, y 1, y 2, if b3 then loc3.1 + 1 else loc3.1] = ![y 0, y 1, y 2, y 3]
      rw [hb3]
    rw [htr]
    funext t; fin_cases t <;> rfl
  · rintro ⟨noise, rfl⟩
    have hcompat4 : ∀ (y : Fin 4 → Fin 5),
        (c5FeedbackTree 4 m.val).compatible pentagonChannel y =
          let p0 := c5Locate 4 m.val
          let p1 := c5Locate 3 (c5NextIdx 4 p0.1 (y 0) p0.2)
          let p2 := c5Locate 2 (c5NextIdx 3 p1.1 (y 1) p1.2)
          let p3 := c5Locate 1 (c5NextIdx 2 p2.1 (y 2) p2.2)
          pentagonChannel.canEmit p0.1 (y 0) &&
          (pentagonChannel.canEmit p1.1 (y 1) &&
            (pentagonChannel.canEmit p2.1 (y 2) &&
              (pentagonChannel.canEmit p3.1 (y 3) && true))) := fun _ => rfl
    rcases hx0 : c5Locate 4 m.val with ⟨x0, l0⟩
    set y0 : Fin 5 := if noise 0 then x0 + 1 else x0
    rcases hx1 : c5Locate 3 (c5NextIdx 4 x0 y0 l0) with ⟨x1, l1⟩
    set y1 : Fin 5 := if noise 1 then x1 + 1 else x1
    rcases hx2 : c5Locate 2 (c5NextIdx 3 x1 y1 l1) with ⟨x2, l2⟩
    set y2 : Fin 5 := if noise 2 then x2 + 1 else x2
    rcases hx3 : c5Locate 1 (c5NextIdx 2 x2 y2 l2) with ⟨x3, l3⟩
    set y3 : Fin 5 := if noise 3 then x3 + 1 else x3
    have htr : c5Feedback26Transcript m noise = ![y0, y1, y2, y3] := by
      dsimp only [c5Feedback26Transcript]
      rw [hx0]; dsimp only
      rw [show (if noise 0 then x0 + 1 else x0) = y0 from rfl, hx1]; dsimp only
      rw [show (if noise 1 then x1 + 1 else x1) = y1 from rfl, hx2]; dsimp only
      rw [show (if noise 2 then x2 + 1 else x2) = y2 from rfl, hx3]
    rw [hcompat4, htr]
    have hv0 : (![y0, y1, y2, y3] : Fin 4 → Fin 5) 0 = y0 := rfl
    have hv1 : (![y0, y1, y2, y3] : Fin 4 → Fin 5) 1 = y1 := rfl
    have hv2 : (![y0, y1, y2, y3] : Fin 4 → Fin 5) 2 = y2 := rfl
    have hv3 : (![y0, y1, y2, y3] : Fin 4 → Fin 5) 3 = y3 := rfl
    rw [hv0, hv1, hv2, hv3, hx0]; dsimp only
    rw [hx1]; dsimp only
    rw [hx2]; dsimp only
    rw [hx3]; dsimp only
    simp only [Bool.and_true, Bool.and_eq_true]
    exact ⟨(hstep _ _).mpr ⟨noise 0, rfl⟩,
           (hstep _ _).mpr ⟨noise 1, rfl⟩,
           (hstep _ _).mpr ⟨noise 2, rfl⟩,
           (hstep _ _).mpr ⟨noise 3, rfl⟩⟩

/-- Explicit decidable `4`-round `M = 26 > 25` zero-error feedback protocol on `C_5`. -/
def c5Feedback26Protocol : FeedbackProtocol pentagonChannel 4 26 where
  strat m := c5FeedbackTree 4 m.val
  zeroError m₁ m₂ y h1 h2 := by
    obtain ⟨n₁, hn₁⟩ := (c5Feedback26_compatible_iff m₁ y).mp h1
    obtain ⟨n₂, hn₂⟩ := (c5Feedback26_compatible_iff m₂ y).mp h2
    have heq : (m₁, n₁) = (m₂, n₂) :=
      c5Feedback26_416_transcripts_injective.2 (hn₁.trans hn₂.symm)
    exact congrArg Prod.fst heq

/-- **Shannon (1956) Theorem 7 Exact Pentagon Feedback Capacity & Explicit Separation
(`shannon56_thm7_pentagon_feedback_separation`):**
Combines all certified bounds on the pentagon channel `C_5`:
1. `Θ(C_5) = √5` (Lovász umbrella + `5`-element independent set in `C_5^{⊠ 2}`);
2. Explicit `4`-round `M = 26` protocol (`416` collision-free input-noise transcripts) certifying
   `26 ≤ M_FB(C_5, 4)` and `√5 < 26^{1/4} ≤ Θ_FB(C_5)`;
3. Exact Shannon Theorem 7 feedback capacity `Θ_FB(C_5) = 5 / 2` (from fractional cover `μ ≡ 1/2`
   and general achievability `q ≡ 1, D = 5, B = 2`);
4. Strict separation `Θ(C_5) = √5 < 26^{1/4} < 5 / 2 = Θ_FB(C_5)`. -/
theorem shannon56_thm7_pentagon_feedback_separation :
    pentagonGraph.shannonCap = Real.sqrt 5 ∧
    Fintype.card (Fin 26 × (Fin 4 → Bool)) = 416 ∧
    26 ≤ feedbackMaxMsgs pentagonChannel 4 ∧
    (26 : ℝ) ^ (1 / 4 : ℝ) ≤ feedbackCap pentagonChannel ∧
    feedbackCap pentagonChannel = 5 / 2 ∧
    Real.sqrt 5 < (26 : ℝ) ^ (1 / 4 : ℝ) ∧
    (26 : ℝ) ^ (1 / 4 : ℝ) < 5 / 2 ∧
    pentagonGraph.shannonCap < feedbackCap pentagonChannel := by
  have hΘ := pentagon_shannonCap_eq_sqrt5.1
  have h416 := c5Feedback26_416_transcripts_injective.1
  have hM26 : 26 ≤ feedbackMaxMsgs pentagonChannel 4 :=
    le_feedbackMaxMsgs ⟨c5Feedback26Protocol⟩
  have h26root : (26 : ℝ) ^ (1 / 4 : ℝ) ≤ feedbackCap pentagonChannel := by
    have hle : (26 : ℝ) ≤ (feedbackMaxMsgs pentagonChannel 4 : ℝ) := by exact_mod_cast hM26
    have hr := feedbackCap_ge_root pentagonChannel (T := 4) (by decide)
    have hpow : (26 : ℝ) ^ (1 / 4 : ℝ) ≤
        (feedbackMaxMsgs pentagonChannel 4 : ℝ) ^ (1 / (4 : ℝ)) :=
      Real.rpow_le_rpow (by norm_num) hle (by positivity)
    have hcast : ((4 : ℕ) : ℝ) = (4 : ℝ) := by norm_num
    rw [hcast] at hr
    exact hpow.trans hr
  -- Upper bound `Θ_FB(C_5) ≤ 5 / 2` via uniform fractional output cover `μ ≡ 1 / 2`.
  let cov : FractionalOutputCover pentagonChannel :=
    { weight := fun _ => 1 / 2
      nonneg := fun _ => by norm_num
      covers := fun x => by
        have hsum : (∑ y : Fin 5, if pentagonChannel.canEmit x y = true then (1 / 2 : ℝ) else 0) = 1 := by
          fin_cases x <;> norm_num [pentagonChannel, Fin.sum_univ_five]
        linarith }
  have hFB_ub : feedbackCap pentagonChannel ≤ 5 / 2 := by
    have h := (shannon56_thm7_converse_upper_bound cov).2
    have htot : cov.totalWeight = 5 / 2 := by
      unfold FractionalOutputCover.totalWeight
      simp [cov]; norm_num
    linarith
  -- Lower bound `5 / 2 ≤ Θ_FB(C_5)` via general Theorem 7 achievability (`q ≡ 1, D = 5, B = 2`).
  have hFB_lb : (5 / 2 : ℝ) ≤ feedbackCap pentagonChannel := by
    have hsep : ∀ y : Fin 5,
        ¬(pentagonChannel.canEmit 0 y = true ∧ pentagonChannel.canEmit 2 y = true) := by
      decide
    have hload : ∀ y : Fin 5,
        (∑ x : Fin 5, if pentagonChannel.canEmit x y = true then (1 : ℕ) else 0) ≤ 2 := by
      decide
    have hD : ∑ _x : Fin 5, (1 : ℕ) = 5 := by decide
    have h := shannon56_thm7_general_achievability hsep (fun _ => 1) 2 (by decide)
      (by rw [hD]; decide) hload
    rw [hD] at h
    norm_num at h ⊢
    exact h
  have hFB_eq : feedbackCap pentagonChannel = 5 / 2 := le_antisymm hFB_ub hFB_lb
  have hlt1 : Real.sqrt 5 < (26 : ℝ) ^ (1 / 4 : ℝ) := by
    have h5 : Real.sqrt 5 = (25 : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      have : (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h5]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  have hlt2 : (26 : ℝ) ^ (1 / 4 : ℝ) < 5 / 2 := by
    have h52 : (5 / 2 : ℝ) = ((625 / 16 : ℝ)) ^ (1 / 4 : ℝ) := by
      have : (625 / 16 : ℝ) = (5 / 2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h52]
    exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hΘ, h416, hM26, h26root, hFB_eq, hlt1, hlt2, by linarith⟩

end PentagonFeedbackWitness

end PNP.ShannonZeroErrorFeedbackCore
