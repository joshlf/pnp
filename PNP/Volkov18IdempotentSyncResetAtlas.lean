/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Moore56SequentialMachineCore
import PNP.Moore56HomingAndSyncCore
import PNP.Moore56GedankenExperimentsTheorem
import PNP.GK12DigraphIntervalCore
import PNP.Volkov18HigginsIdempotentCore
import PNP.Volkov18CernyExactAndLowRankTheorem
import PNP.Volkov18BinaryIdempotentSharpBoundTheorem

/-!
# Synchronizing Automata with Idempotent Letters of Low Rank — Unified Atlas (Volkov 2019)

Unified zero-black-box, zero-`Real`, zero-`ℚ`, zero-`MeasureTheory`, zero-direct-Mathlib-import
atlas packaging every definition, lemma, theorem, corollary, erratum repair, concrete witness, and
cross-anchor bridge for Mikhail V. Volkov, *"Slowly Synchronizing Automata with Idempotent Letters
of Low Rank"*, *Journal of Automata, Languages and Combinatorics* 24(2–4):375–386 (2019)
(`https://doi.org/10.25596/jalc-2019-375`, `https://doi.org/10.48550/arXiv.1807.07048`):

1. **`Moore56` and `GK12` Bridges (`Section 1`):** lifts the Higgins doubling construction to
   `PNP.Moore56SequentialMachineCore.MooreMach` (`higginsMooreMach`), upgrades
   `PNP.Moore56GedankenExperimentsTheorem.cernyMach` (`n = 2..4` BFS) to exact `rt = (n - 1)²`
   for all `n ≥ 2` strictly beating `moore56_sync_word_cubic_bound`, upgrades binary idempotent
   `MooreMach` synchronization from cubic to `≤ |Q| - 1`, and proves every `≤ 2`-idempotent
   automaton satisfies `GK12DigraphIntervalCore.DetAuto.SatisfiesCernyConjecture`.
2. **Kernel-Verified Concrete Witnesses (`Section 2`):** collects concrete witnesses for `B_2`
   (`rt = 1 ≠ 0`), `B_4` (`rt = 2`, non-proper via `[none, some true]`), `B_6` (`rt = 8`, proper),
   `I_1..I_7` (`rt = 0..6`), `flipFlopAuto` (`rt = 1`), Gusev's `1`-transition perturbation `G_7`
   (`rt = 16 > 6`), and the `Lemma 4` exact-size 4-state boundary control.
3. **Master Package and Atlas Theorem (`Section 3`):** bundles the entire Volkov 2019 paper
   plus inline general Černý and Rees-quotient proofs inside `Volkov18IdempotentSyncResetPackage`
   and certifies it in `volkov18_idempotent_sync_reset_atlas`.
-/

set_option autoImplicit false

namespace PNP.Volkov18IdempotentSyncResetAtlas

open PNP.Moore56SequentialMachineCore
open PNP.Moore56HomingAndSyncCore
open PNP.Moore56GedankenExperimentsTheorem
open PNP.GK12DigraphIntervalCore
open PNP.GK12DigraphIntervalCore.DetAuto
open PNP.Volkov18HigginsIdempotentCore
open PNP.Volkov18CernyExactAndLowRankTheorem
open PNP.Volkov18BinaryIdempotentSharpBoundTheorem

/-! ## Section 1: `Moore56` and `GK12` Cross-Anchor Bridges -/

section AnchorBridges

variable {Q α Ω : Type*}

/-- Lifts the Higgins doubling transformation to `MooreMach` by copying state outputs across
both state copies `Q ⊕ Q` and projecting via `higginsAuto` on transitions. -/
def higginsMooreMach (M : MooreMach Q α Ω) : MooreMach (Q ⊕ Q) (Option α) Ω where
  step := (higginsAuto (mooreToDetAuto M)).step
  out
    | Sum.inl q => M.out q
    | Sum.inr q => M.out q

/-- The underlying `DetAuto` of `higginsMooreMach M` is definitionally `higginsAuto`. -/
theorem mooreToDetAuto_higginsMooreMach (M : MooreMach Q α Ω) :
    mooreToDetAuto (higginsMooreMach M) = higginsAuto (mooreToDetAuto M) := rfl

/-- `higginsMooreMach M` has all letters idempotent of exact rank `|Q|`. -/
theorem higginsMooreMach_lemma1 [Fintype Q] [DecidableEq Q] (M : MooreMach Q α Ω) :
    AllLettersIdempotent (mooreToDetAuto (higginsMooreMach M)) ∧
      ∀ θ : Option α, letterRank (mooreToDetAuto (higginsMooreMach M)) θ = Fintype.card Q := by
  refine ⟨higginsAuto_allLettersIdempotent _, fun θ => ?_⟩
  exact (higginsAuto_letterRank (mooreToDetAuto M) θ).1

/-- Repaired `Theorem 2` lifted to `MooreMach`: `higginsMooreMach M` is synchronizable iff `M`
is synchronizable, doubles the exact reset threshold for `|Q| ≥ 2`, and has `rt = 1` vs `0`
at `|Q| = 1`. -/
theorem higginsMooreMach_theorem2 [Fintype Q] (M : MooreMach Q α Ω) :
    (Moore56HomingAndSyncCore.IsSynchronizable (higginsMooreMach M) ↔
      Moore56HomingAndSyncCore.IsSynchronizable M) ∧
    (2 ≤ Fintype.card Q → ∀ k : ℕ,
      HasResetThreshold (mooreToDetAuto M) k →
      HasResetThreshold (mooreToDetAuto (higginsMooreMach M)) (2 * k)) ∧
    (Fintype.card Q = 1 →
      HasResetThreshold (mooreToDetAuto M) 0 ∧
      HasResetThreshold (mooreToDetAuto (higginsMooreMach M)) 1) := by
  refine ⟨?_, fun hQ k hk => higginsAuto_hasResetThreshold_of_two_le hQ _ k hk,
    fun hQ => higginsAuto_hasResetThreshold_of_card_one hQ _⟩
  rw [← mooreToDetAuto_isSynchronizable_iff, mooreToDetAuto_higginsMooreMach,
    ← mooreToDetAuto_isSynchronizable_iff]
  exact higginsAuto_isSynchronizable_iff (mooreToDetAuto M)

/-- **Strict Upgrade over `Moore56` Cubic and Bounded-`n` Černý Theorems:**
for every `n ≥ 2`, `Moore56GedankenExperimentsTheorem.cernyMach n` has exact reset threshold
`(n - 1)²`, and for every `n ≥ 3` this strictly beats `moore56_sync_word_cubic_bound`. -/
theorem volkov18_upgrades_moore56_cerny_and_cubic :
    (∀ (n : ℕ) (hn : 2 ≤ n),
      HasResetThreshold (mooreToDetAuto (cernyMach n hn)) ((n - 1) ^ 2) ∧
      resetThreshold (mooreToDetAuto (cernyMach n hn)) = (n - 1) ^ 2) ∧
    (∀ N : ℕ, 3 ≤ N → (N - 1) ^ 2 < (N - 1) * N * (N - 1) / 2) := by
  refine ⟨fun n hn => ⟨?_, cernyMach_resetThreshold_eq n hn⟩, fun N hN => ?_⟩
  · rw [← cernyAuto_eq_mooreToDetAuto n hn]
    exact cernyAuto_hasResetThreshold n hn
  · have heven : 2 ∣ N * (N - 1) := even_mul_pred N
    obtain ⟨m, hm⟩ := heven
    have hdiv : (N - 1) * N * (N - 1) / 2 = (N - 1) * m := by
      have hmul : (N - 1) * N * (N - 1) = 2 * ((N - 1) * m) := by
        calc (N - 1) * N * (N - 1) = (N - 1) * (N * (N - 1)) := by ring
          _ = (N - 1) * (2 * m) := by rw [hm]
          _ = 2 * ((N - 1) * m) := by ring
      rw [hmul, Nat.mul_div_right _ (by omega)]
    rw [hdiv]
    have h2 : 2 * (N - 1) < 2 * m := by
      have : 2 * m = N * (N - 1) := hm.symm
      zify [show 1 ≤ N by omega] at hN this ⊢
      nlinarith
    have hlt : N - 1 < m := by omega
    calc (N - 1) ^ 2 = (N - 1) * (N - 1) := sq (N - 1)
      _ < (N - 1) * m := Nat.mul_lt_mul_of_pos_left hlt (by omega)

/-- **Linear Upgrade over `Moore56` Cubic Bound for Binary Idempotent Machines:**
every finite nonempty synchronizing `MooreMach` with at most two idempotent input letters admits
a synchronizing word of length at most `|Q| - 1`. -/
theorem volkov18_binary_idempotent_moore56_bound [Fintype Q] [Nonempty Q] [Fintype α]
    (hAlpha : Fintype.card α ≤ 2) (M : MooreMach Q α Ω)
    (hIdem : AllLettersIdempotent (mooreToDetAuto M))
    (hSync : Moore56HomingAndSyncCore.IsSynchronizable M) :
    ∃ w : List α, Moore56HomingAndSyncCore.IsSyncWord M w ∧ w.length ≤ Fintype.card Q - 1 := by
  have hSyncA := (mooreToDetAuto_isSynchronizable_iff M).mpr hSync
  obtain ⟨w, hw, hlen⟩ := volkov18_prop5_binary_idempotent_rt_le hAlpha (mooreToDetAuto M) hIdem hSyncA
  exact ⟨w, (mooreToDetAuto_isSyncWord_iff M w).mp hw, hlen⟩

/-- **Bridge to `GK12DigraphIntervalCore`:** every finite nonempty automaton with at most two
idempotent input letters satisfies `DetAuto.SatisfiesCernyConjecture` (with linear bound
`|Q| - 1 ≤ (|Q| - 1)²`). -/
theorem volkov18_binary_idempotent_satisfies_cerny [Fintype Q] [Nonempty Q] [Fintype α]
    (hAlpha : Fintype.card α ≤ 2) (A : DetAuto Q α) (hIdem : AllLettersIdempotent A) :
    A.SatisfiesCernyConjecture := by
  intro hSync
  obtain ⟨w, hw, hlen⟩ := volkov18_prop5_binary_idempotent_rt_le hAlpha A hIdem hSync
  refine ⟨w, hw, le_trans hlen ?_⟩
  exact Nat.le_self_pow (by decide) _

end AnchorBridges

/-! ## Section 2: Consolidated Kernel-Verified Concrete Witnesses -/

section ConcreteWitnesses

/-- **Concrete `B_2`, `B_4`, `B_6` Witnesses (Repaired Theorem 2 and Corollary 3):**
- `B_2 = volkovB 1`: `2` states, `3` idempotent rank-`1` letters, `rt = 1 ≠ 0`, NOT proper.
- `B_4 = volkovB 2`: `4` states, `3` idempotent rank-`2` letters, `rt = 2`, NOT proper
  (synchronized by `[none, some true]` omitting `some false`).
- `B_6 = volkovB 3`: `6` states, `3` idempotent rank-`3` letters, `rt = 8`, proper. -/
theorem volkov18_concrete_b_witnesses :
    (HasResetThreshold (volkovB 1 (by omega)) 1 ∧ ¬ IsProperSync (volkovB 1 (by omega))) ∧
    (HasResetThreshold (volkovB 2 (by omega)) 2 ∧
      (volkovB 2 (by omega)).IsSyncWord [none, some true] ∧
      ¬ IsProperSync (volkovB 2 (by omega))) ∧
    (HasResetThreshold (volkovB 3 (by omega)) 8 ∧ IsProperSync (volkovB 3 (by omega))) := by
  have hb2 := volkovB_one_boundary.1
  have hb2_np : ¬ IsProperSync (volkovB 1 (by omega)) := by
    intro hp
    have := (volkovB_isProperSync_iff 1 (by omega)).mp hp
    omega
  have hb4 := (volkovB_hasResetThreshold 2 (by omega)).1
  have hb4_np := volkovB_four_not_proper
  have hb6 := (volkovB_hasResetThreshold 3 (by omega)).1
  have hb6_p := (volkovB_isProperSync_iff 3 (by omega)).mpr (by omega)
  refine ⟨⟨hb2, hb2_np⟩, ⟨hb4, hb4_np.1, hb4_np.2.2⟩, ⟨hb6, hb6_p⟩⟩

/-- **Concrete `I_1..I_7`, Flip-Flop, Gusev `G_7`, and `Lemma 4` Boundary Witnesses:**
certifies exact tightness `rt(I_k) = k - 1` for `k = 1..7`, strongly connected `flipFlopAuto`
(`rt = 1`), Gusev's single-transition jump `rt(G_7) = 16 > 6 = rt(I_7)`, and the 4-state
`Lemma 4` exact-size boundary control. -/
theorem volkov18_concrete_sharpness_and_controls :
    (HasResetThreshold (volkovI 1 (by omega)) 0 ∧
      HasResetThreshold (volkovI 2 (by omega)) 1 ∧
      HasResetThreshold (volkovI 3 (by omega)) 2 ∧
      HasResetThreshold (volkovI 4 (by omega)) 3 ∧
      HasResetThreshold (volkovI 5 (by omega)) 4 ∧
      HasResetThreshold (volkovI 6 (by omega)) 5 ∧
      HasResetThreshold (volkovI 7 (by omega)) 6) ∧
    (AllLettersIdempotent flipFlopAuto ∧
      flipFlopAuto.StronglyConnected ∧
      HasResetThreshold flipFlopAuto 1) ∧
    (IsIdempotentLetter gusevG7 false ∧
      ¬ IsIdempotentLetter gusevG7 true ∧
      HasResetThreshold gusevG7 16 ∧
      resetThreshold (volkovI 7 (by omega)) = 6) ∧
    (lemma4ExactSizeCounterexample.IsSyncWord [false, true, false, false, true] ∧
      (∀ w : List Bool, w.length ≤ 3 → ¬ lemma4ExactSizeCounterexample.IsSyncWord w)) := by
  refine ⟨⟨volkovI_hasResetThreshold 1 (by omega), volkovI_hasResetThreshold 2 (by omega),
    volkovI_hasResetThreshold 3 (by omega), volkovI_hasResetThreshold 4 (by omega),
    volkovI_hasResetThreshold 5 (by omega), volkovI_hasResetThreshold 6 (by omega),
    volkovI_hasResetThreshold 7 (by omega)⟩,
    ⟨flipFlopAuto_allLettersIdempotent, flipFlopAuto_stronglyConnected,
      flipFlopAuto_hasResetThreshold⟩,
    ⟨gusevG7_properties.1, gusevG7_properties.2.1, gusevG7_properties.2.2.2.2.1,
      gusevG7_properties.2.2.2.2.2.2⟩,
    ⟨lemma4_exact_size_boundary_witness.1, lemma4_exact_size_boundary_witness.2.1⟩⟩

end ConcreteWitnesses

/-! ## Section 3: Master Package Structure and Flagship Atlas Theorem -/

/-- **Unified Volkov (2019) Theorem Package:** collects all main theorems, inline Černý and
Rees-quotient proofs, repaired boundary theorems, concrete witnesses, and `Moore56`/`GK12`
cross-anchor bridges. -/
structure Volkov18IdempotentSyncResetPackage : Prop where
  -- Lemma 1: Every letter of `H(A)` is idempotent and has exact rank `|Q| = |Q ⊕ Q| / 2`.
  lemma1_idempotent_rank :
    ∀ {Q α : Type} [Fintype Q] [DecidableEq Q] (A : DetAuto Q α) (θ : Option α),
      AllLettersIdempotent (higginsAuto A) ∧
      letterRank (higginsAuto A) θ = Fintype.card Q ∧
      2 * letterRank (higginsAuto A) θ = Fintype.card (Q ⊕ Q)
  -- Repaired Theorem 2 (`|Q| ≥ 2` and `|Q| = 1`): `H(A)` is synchronizing iff `A` is,
  -- `rt(H(A)) = 2 * rt(A)` for `|Q| ≥ 2`, while `rt(A) = 0` and `rt(H(A)) = 1` for `|Q| = 1`.
  repaired_theorem2 :
    (∀ {Q α : Type} (A : DetAuto Q α),
      (higginsAuto A).IsSynchronizable ↔ A.IsSynchronizable) ∧
    (∀ {Q α : Type} [Fintype Q] (_ : 2 ≤ Fintype.card Q) (A : DetAuto Q α) (k : ℕ),
      HasResetThreshold A k → HasResetThreshold (higginsAuto A) (2 * k)) ∧
    (∀ {Q α : Type} [Fintype Q] (_ : Fintype.card Q = 1) (A : DetAuto Q α),
      HasResetThreshold A 0 ∧ HasResetThreshold (higginsAuto A) 1)
  -- Section 4 Preservation: `H(A)` preserves strong connectivity (for nonempty alphabets)
  -- and essential-letter / proper synchronization (for `|Q| ≥ 2`).
  section4_preservation :
    (∀ {Q α : Type} [Nonempty α] (A : DetAuto Q α),
      (higginsAuto A).StronglyConnected ↔ A.StronglyConnected) ∧
    (∀ {Q α : Type} [Fintype Q] [Fintype α] (_ : 2 ≤ Fintype.card Q) (_ : 2 < Fintype.card α)
      (A : DetAuto Q α), IsProperSync (higginsAuto A) ↔ IsProperSync A)
  -- Inline General Černý Theorem: `rt(cernyAuto n) = (n - 1)²` for every `n ≥ 2`.
  general_cerny_exact :
    ∀ (n : ℕ) (hn : 2 ≤ n),
      HasResetThreshold (cernyAuto n (by omega)) ((n - 1) ^ 2)
  -- Repaired Corollary 3 (`B_{2n} := H(C_n)`): for `n ≥ 2` (`m = 2n ≥ 4`), `volkovB n`
  -- is a `3`-letter `2n`-state automaton with idempotent letters of rank `n` and exact reset
  -- threshold `2(n - 1)² = m² / 2 - 2m + 2`, proper iff `n ≥ 3` (`m ≥ 6`), beating Gusev's
  -- binary rank lower bound `r² - r - 1` for all `r ≥ 2`.
  repaired_corollary3 :
    (∀ (n : ℕ) (hn : 2 ≤ n),
      HasResetThreshold (volkovB n (by omega)) (2 * (n - 1) ^ 2) ∧
      2 * (n - 1) ^ 2 = (2 * n) ^ 2 / 2 - 2 * (2 * n) + 2) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n), IsProperSync (volkovB n hn) ↔ 3 ≤ n) ∧
    (∀ r : ℕ, 2 ≤ r → r ^ 2 - r - 1 < 2 * (r - 1) ^ 2)
  -- Proposition 5 (Sharp Linear Binary Idempotent Bound): every finite nonempty
  -- synchronizing automaton over at most 2 idempotent input letters has `rt(A) ≤ |Q| - 1`; if it
  -- is strongly connected then `|Q| ≤ 2` (`rt ≤ min 1 (|Q| - 1)`), and `I_n` attains exact
  -- `rt(I_n) = n - 1` for every `n ≥ 1`.
  proposition5_and_sharpness :
    (∀ {Q α : Type} [Fintype Q] [Nonempty Q] [Fintype α]
      (_ : Fintype.card α ≤ 2) (A : DetAuto Q α),
      AllLettersIdempotent A → A.IsSynchronizable →
      ∃ w : List α, A.IsSyncWord w ∧ w.length ≤ Fintype.card Q - 1) ∧
    (∀ {Q α : Type} [Fintype Q] [Nonempty Q] [Fintype α]
      (_ : Fintype.card α ≤ 2) (F : DetAuto Q α),
      AllLettersIdempotent F → F.StronglyConnected → F.IsSynchronizable →
      Fintype.card Q ≤ 2 ∧
      ∃ w : List α, F.IsSyncWord w ∧ w.length ≤ min 1 (Fintype.card Q - 1)) ∧
    (∀ (n : ℕ) (hn : 1 ≤ n),
      AllLettersIdempotent (volkovI n hn) ∧ HasResetThreshold (volkovI n hn) (n - 1))
  -- Gusev `G_7` Jump and `B_2` / `B_4` / `B_6` Concrete Witnesses:
  concrete_witnesses :
    HasResetThreshold gusevG7 16 ∧
    resetThreshold (volkovI 7 (by omega)) = 6 ∧
    HasResetThreshold (volkovB 1 (by omega)) 1 ∧
    ¬ IsProperSync (volkovB 2 (by omega)) ∧
    IsProperSync (volkovB 3 (by omega))
  -- `Moore56` and `GK12` Cross-Anchor Bridges:
  anchor_bridges :
    (∀ (n : ℕ) (hn : 2 ≤ n),
      resetThreshold (mooreToDetAuto (cernyMach n hn)) = (n - 1) ^ 2) ∧
    (∀ N : ℕ, 3 ≤ N → (N - 1) ^ 2 < (N - 1) * N * (N - 1) / 2) ∧
    (∀ {Q α Ω : Type} [Fintype Q] [Nonempty Q] [Fintype α]
      (_ : Fintype.card α ≤ 2) (M : MooreMach Q α Ω),
      AllLettersIdempotent (mooreToDetAuto M) →
      Moore56HomingAndSyncCore.IsSynchronizable M →
      ∃ w : List α, Moore56HomingAndSyncCore.IsSyncWord M w ∧ w.length ≤ Fintype.card Q - 1) ∧
    (∀ {Q α : Type} [Fintype Q] [Nonempty Q] [Fintype α]
      (_ : Fintype.card α ≤ 2) (A : DetAuto Q α),
      AllLettersIdempotent A → A.SatisfiesCernyConjecture)

/-- **Master Atlas Theorem (`volkov18_idempotent_sync_reset_atlas`):** proves the complete
`Volkov18IdempotentSyncResetPackage` with zero custom axioms and zero `Mathlib` direct imports. -/
theorem volkov18_idempotent_sync_reset_atlas : Volkov18IdempotentSyncResetPackage where
  lemma1_idempotent_rank := fun A θ =>
    ⟨higginsAuto_allLettersIdempotent A, higginsAuto_letterRank A θ⟩
  repaired_theorem2 :=
    ⟨fun A => higginsAuto_isSynchronizable_iff A,
     fun hQ A k hk => higginsAuto_hasResetThreshold_of_two_le hQ A k hk,
     fun hQ A => higginsAuto_hasResetThreshold_of_card_one hQ A⟩
  section4_preservation :=
    ⟨fun A => higginsAuto_stronglyConnected_iff A,
     fun hQ hAlpha A => higginsAuto_isProperSync_iff_of_nonbinary hQ hAlpha A⟩
  general_cerny_exact := fun n hn => cernyAuto_hasResetThreshold n hn
  repaired_corollary3 :=
    ⟨fun n hn => ⟨(volkovB_hasResetThreshold n hn).1, (volkovB_hasResetThreshold n hn).2.1⟩,
     fun n hn => volkovB_isProperSync_iff n hn,
     fun r hr => volkovB_beats_gusev_rank_bound r hr⟩
  proposition5_and_sharpness :=
    ⟨fun hAlpha A hIdem hSync => volkov18_prop5_binary_idempotent_rt_le hAlpha A hIdem hSync,
     fun hAlpha F hIdem hSC hSync =>
       let h := sc_two_idempotent_classification hAlpha F hIdem hSC hSync
       ⟨h.1, h.2.1⟩,
     fun n hn => ⟨volkovI_allLettersIdempotent n hn, volkovI_hasResetThreshold n hn⟩⟩
  concrete_witnesses :=
    ⟨volkov18_concrete_sharpness_and_controls.2.2.1.2.2.1,
     volkov18_concrete_sharpness_and_controls.2.2.1.2.2.2,
     volkov18_concrete_b_witnesses.1.1,
     volkov18_concrete_b_witnesses.2.1.2.2,
     volkov18_concrete_b_witnesses.2.2.2⟩
  anchor_bridges :=
    ⟨fun n hn => cernyMach_resetThreshold_eq n hn,
     fun N hN => volkov18_upgrades_moore56_cerny_and_cubic.2 N hN,
     fun hAlpha M hIdem hSync => volkov18_binary_idempotent_moore56_bound hAlpha M hIdem hSync,
     fun hAlpha A hIdem => volkov18_binary_idempotent_satisfies_cerny hAlpha A hIdem⟩

end PNP.Volkov18IdempotentSyncResetAtlas
